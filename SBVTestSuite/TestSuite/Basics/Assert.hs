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
   , assertionPaths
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

-- Check the model, and require exactly one result even when the checked
-- expression is shared. An empty result would also pass 'all isSafe'.
assertionPaths :: TestTree
assertionPaths = testGroup "assertion paths"
  [ testCase "first use guarded" $ violation $ \x -> let y = w x in ite (x .< 255) y (y + 1)
  , testCase "first use unguarded at 255" $ violation $ \x -> let y = w x in ite (x .== 255) (y + 1) y
  , testCase "shared parent" $ violation $ \x -> let y = w x + 1 in ite (x .< 255) y (y + 1)
  , testCase "shared across outputs" $ violation $ \x -> let y = w x in (ite (x .< 255) y 0, y)
  , testCase "one guarded use" $ guarded $ \x -> ite (x .< 255) (w x) 0
  , testCase "both uses guarded" $ guarded $ \x -> let y = w x in ite (x .< 100) y (ite (x .< 200) (y + 1) 0)
  , testCase "different inner guards" $ guarded $ \x ->
      let y = w x in ite (x .< 100) (ite (x .> 10) y 0) (ite (x .< 200) y 0)
  , testCase "guard inside shared parent" $ guarded $ \x -> let y = ite (x .< 255) (w x) 0 in ite (x .< 100) y (y + 1)
  , testCase "shared across Boolean guards" $ violation $ \x -> let p = b x in (x .< 255 .&& p, x .< 255 .|| p)
  , testCase "same tag and result, different assertions" $ do
      results <- safe $ \x -> (ite (x .< 255) (w x) 0, sAssert Nothing "below 255" (x ./= 0) x)
      case results of
        [SafeResult (_, _, Unsatisfiable{}), SafeResult (_, _, Satisfiable{})] -> pure ()
        _ -> assertFailure (show results)
  , testCase "and guard" $ guarded $ \x -> x .< 255 .&& b x
  , testCase "or guard" $ guarded $ \x -> x .== 255 .|| b x
  , testCase "implication guard" $ guarded $ \x -> x .< 255 .=> b x
  , testCase "strict left operands" $ mapM_ violation
      [ \x -> b x .&& sFalse, \x -> b x .|| sTrue, \x -> b x .=> sTrue
      , \x -> b x .~& sFalse, \x -> b x .~| sTrue
      , \x -> sAnd [b x, sFalse], \x -> sOr [b x, sTrue]
      , \x -> sAll id [b x, sFalse], \x -> sAny id [b x, sTrue]
      ]
  , testCase "skip unused right operands" $ do
      assertEqual "and" (Just False) (unliteral (sFalse .&& undefined))
      assertEqual "or" (Just True) (unliteral (sTrue .|| undefined))
      assertEqual "implies" (Just True) (unliteral (sFalse .=> undefined))
      assertEqual "guard at 255" (Just True) (unliteral (literal 255 .< (255 :: SWord8) .=> b 255))
      results <- safe $ \x -> (sFalse .&& b x, sTrue .|| b x, sFalse .=> b x)
      assert $ null results
  ]
  where w :: SWord8 -> SWord8
        w x = sAssert Nothing "below 255" (x .< 255) x
        b x = w x .== 1

        violation f = do
          results <- safe (f <$> (sWord8 "x" :: Symbolic SWord8))
          case results of
            [SafeResult (_, "below 255", r@Satisfiable{})] ->
              assertEqual "counterexample" (Just (255 :: Word8)) (getModelValue "x" r)
            _ -> assertFailure (show results)

        guarded f = do
          results <- safe f
          case results of
            [SafeResult (_, "below 255", Unsatisfiable{})] -> pure ()
            _ -> assertFailure (show results)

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
