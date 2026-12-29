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

import Control.Monad (when)
import Data.List (isPrefixOf)
import qualified Data.Map.Strict as Map
import Data.SBV.Control (SMTOption(ProduceUnsatCores))
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import Test.Tasty.HUnit (assertEqual)

import Utils.SBVTestFramework

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Assert"
   [ goldenCapturedIO "safe1" $ t $ \x -> sAssert Nothing "safe1" (x .> (2::SInteger)) (x .== 12)
   , goldenCapturedIO "safe2" $ t $ \x -> sAssert Nothing "safe2" (x .> (2::SInteger)) (12::SInteger)
   , safeReturns
   , sharedAssertions
   , multipleChecks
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

-- Every use of a shared expression contributes to the same assertion.
-- Check the exact number of results too, since all isSafe [] is True.
sharedAssertions :: TestTree
sharedAssertions = testGroup "shared assertions"
  [ testCase "first use guarded" $ violation $ \x -> let y = w x in ite (x .< 255) y (y + 1)
  , testCase "branches reversed" $ violation $ \x -> let y = w x in ite (x .== 255) (y + 1) y
  , testCase "shared parent" $ violation $ \x -> let y = w x + 1 in ite (x .< 255) y (y + 1)
  , testCase "a comparison that folds still checks its operand" $ violation $ \x -> let y = w x in y .== y
  , testCase "shared across outputs" $ violation $ \x -> let y = w x in (ite (x .< 255) y 0, y)
  , testCase "later guard depends on earlier use" $ violation $ \x ->
      let y = w x
          a = ite (x .< 255) y 0
      in ite (a .> 3) a (y + 1)
  , testCase "shared across Boolean guards" $ violation $ \x ->
      let p = w x .== 1 in (x .< 255 .&& p, x .< 255 .|| p)
  , testCase "one guarded use" $ guarded $ \x -> ite (x .< 255) (w x) 0
  , testCase "different inner guards" $ guarded $ \x ->
      let y = w x in ite (x .< 100) (ite (x .> 10) y 0) (ite (x .< 200) y 0)
  , testCase "guard inside shared parent" $ guarded $ \x ->
      let y = ite (x .< 255) (w x) 0 in ite (x .< 100) y (y + 1)
  , testCase "same message and value, distinct assertions" $ do
      results <- safe $ do x <- sWord8 "x"
                           pure (ite (x .< 255) (w x) 0, sAssert Nothing "below 255" (x ./= 0) x)
      case results of
        [SafeResult (_, _, Unsatisfiable{}), SafeResult (_, _, r@Satisfiable{})] ->
          assertEqual "second assertion" (Just (0 :: Word8)) (getModelValue "x" r)
        _ -> assertFailure (show results)
  ]
  where w :: SWord8 -> SWord8
        w x = sAssert Nothing "below 255" (x .< 255) x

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

-- Satisfiable, unsatisfiable, then satisfiable with a different witness.
-- Each result must come from its own check, including on the fallback paths.
multipleChecks :: TestTree
multipleChecks = testGroup "multiple safety checks"
  [ testCase "Z3 assumptions" $ check z3 False (Just "(check-sat-assuming ")
  , testCase "cvc5" $ check cvc5 False Nothing
  , testCase "custom command" $ check z3{satCmd = "(check-sat-using smt)"} False Nothing
  , testCase "unsat cores" $ check z3 True Nothing
  ]
  where check cfg cores assuming = withSystemTempDirectory "sbv-safe" $ \dir -> do
          let logFile = dir </> "safe.smt2"
          results <- safeWith cfg{transcript = Just logFile} $ do
            when cores $ setOption (ProduceUnsatCores True)
            x <- sWord8 "x"
            namedConstraint "positive" (x .> 0)
            pure (sAssert Nothing "first"  (x ./= 255) x,
                  sAssert Nothing "second" (x ./= 0)   x,
                  sAssert Nothing "third"  (x ./= 1)   x)
          case results of
            [SafeResult (_, "first", a@Satisfiable{}), SafeResult (_, "second", Unsatisfiable _ core), SafeResult (_, "third", b@Satisfiable{})] -> do
              assertEqual "first" (Just (255 :: Word8)) (getModelValue "x" a)
              assertEqual "core" (if cores then Just ["positive"] else Nothing) core
              assertEqual "third" (Just (1 :: Word8)) (getModelValue "x" b)
            _ -> assertFailure (show results)
          commands <- lines <$> readFile logFile
          let checks = filter (isPrefixOf "(check-sat") commands
              frames = filter (`elem` ["(push 1)", "(pop 1)"]) commands
          case assuming of
            Just prefix -> do
              length checks == 3 && all (isPrefixOf prefix) checks @? show checks
              assertEqual "no assertion frames" [] frames
            Nothing -> do
              assertEqual "configured command" (replicate 3 (satCmd cfg)) checks
              assertEqual "one frame per check" (concat (replicate 3 ["(push 1)", "(pop 1)"])) frames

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
