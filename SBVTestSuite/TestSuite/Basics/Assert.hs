-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Assert
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test the sAssert feature.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleContexts #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Assert(tests) where

import qualified Data.Map.Strict as Map
import Test.Tasty.HUnit (assertEqual)

import Utils.SBVTestFramework

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Assert"
   [ goldenCapturedIO "safe1" $ t $ \x -> sAssert Nothing "safe1" (x .> (2::SInteger)) (x .== 12)
   , goldenCapturedIO "safe2" $ t $ \x -> sAssert Nothing "safe2" (x .> (2::SInteger)) (12::SInteger)
   , safeReturns
   , testCase "safe ignores unregistered objectives (cvc5)" $ ignoresGoals cvc5
   , testCase "safe ignores unregistered objectives (z3)"   $ ignoresGoals z3
   , testCase "safe restores symbolic tables between assertions" $ do
       results <- safe $ \x ->
         let entry = select [x + 1, x + 2] (0 :: SInteger) x
         in sAssert Nothing "first entry"  (x .== 0 .=> entry .== 1) $
            sAssert Nothing "second entry" (x .== 1 .=> entry .== 3) entry
       assert $ length results == 2 && all isSafe results
   ]
   where t tc goldFile = do r <- safeWith z3{verbose=True, redirectVerbose=Just goldFile} tc
                            appendFile goldFile ("\n FINAL: " ++ show r ++ "\nDONE!")

-- Returning a value must check the same assertions as an explicit output.
safeReturns :: TestTree
safeReturns = testGroup "safeReturns"
  [ testCase "symbolic action" $ do
      results <- safe $ do x <- sInteger "x"
                           pure (positive x)
      case results of
        [SafeResult (_, "positive", r@Satisfiable{})]
          | Just x <- getModelValue "x" r -> assert (x <= (0 :: Integer))
        _ -> assertFailure (show results)
  , testCase "function" $ safe positive >>= violatedOnce
  , testCase "tuple result from a function" $ safe (\x -> (x, x, positive x, x)) >>= violatedOnce
  , testCase "explicit output" $ safe (sInteger "x" >>= output . positive) >>= violatedOnce
  , testCase "explicit output with unit result" $ do
      results <- safe $ do x <- sInteger "x"
                           _ <- output (positive x)
                           pure ()
      violatedOnce results
  , testCase "nested results" $ do
      results <- safeWith z3 $ do
        x <- sInteger "x"
        constrain $ x .>= 0
        pure ([positive x], sAssert Nothing "nonnegative" (x .>= 0) x)
      case results of
        [SafeResult (_, "positive", Satisfiable{}), SafeResult (_, "nonnegative", Unsatisfiable{})] -> pure ()
        _ -> assertFailure (show results)
  , testCase "boolean result is not a constraint" $ do
      results <- safe $ do x <- sInteger "x"
                           pure (positive x .> 0)
      violatedOnce results
  ]
  where positive :: SInteger -> SInteger
        positive x = sAssert Nothing "positive" (x .> 0) x

        violatedOnce [SafeResult (_, "positive", Satisfiable{})] = pure ()
        violatedOnce results                                     = assertFailure (show results)

ignoresGoals :: SMTConfig -> IO ()
ignoresGoals cfg = do
  results <- safeWith cfg $ do
    x <- sInteger "x"
    constrain $ x .>= -1 .&& x .<= 1
    maximize "largest" x
    minimize "smallest" x
    assertWithPenalty "preferZero" (x .== 0) DefaultPenalty
    output $ sAssert Nothing "nonnegative" (x .>= 0) (observe "seen" (x + 2))
  case results of
    [SafeResult (_, "nonnegative", r@Satisfiable{})] -> do
      assert $ null (getModelObjectives r)
      assertEqual "counterexample" (Just (-1 :: Integer)) (getModelValue "x" r)
      assertEqual "observable" (Just (1 :: Integer)) (getModelValue "seen" r)
      assertEqual "only inputs and observables" ["seen", "x"] (Map.keys (getModelDictionary r))
    _ -> assertFailure (show results)
