-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Optimization.AssertWithPenalty
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test suite for optimization routines, soft assertions
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Optimization.AssertWithPenalty(tests) where

import Control.Monad (void)
import Data.SBV.Control (getOptimizeResult, io, query, resetAssertions)
import Test.Tasty.HUnit (assertEqual)
import Utils.SBVTestFramework

-- Test suite
tests :: TestTree
tests =
  testGroup "Optimization.AssertWithPenalty"
    [ goldenVsStringShow "assertWithPenalty1" (optimize Lexicographic assertWithPenalty1)
    , goldenVsStringShow "assertWithPenalty2" (optimize Lexicographic assertWithPenalty2)
    , penaltyGroupNames
    ]

-- A group name identifies which penalties are added together. It must
-- never introduce commands or extra attributes into an assert-soft.
penaltyGroupNames :: TestTree
penaltyGroupNames = testGroup "penaltyGroupNames"
  [ testCase "extra command" $ firstWins "g) (assert false"
  , testCase "second id"     $ firstWins "g :id other"
  , testCase "whitespace"    $ independent "a group" "a group"
  , testCase "quoted alias"  $ independent "A" "|A|"
  , testCase "tracker name"  $ independent "s1" "s1"
  , testCase "punctuation"   $ independent "a|b;\"c" "a|b;\"c"
  , testCase "line break"    $ firstWins "g\n(assert false)"
  , testCase "empty name"    $ independent "" ""
  , testCase "after reset"   $ runSMT $ do
      x <- goals "a group" "a group"
      query $ do getOptimizeResult Independent >>= io . check
                 resetAssertions
                 constrain $ x .>= 0 .&& x .<= 5
                 getOptimizeResult Independent >>= io . check
  ]
  where -- Separate groups are optimized in order, regardless of weight.
        firstWins grp = do
          LexicographicResult r <- optimize Lexicographic $ do
            x <- sInteger "x"
            assertWithPenalty "first"  (x .== 1) (Penalty 1 (Just grp))
            assertWithPenalty "second" (x .== 2) (Penalty 3 (Just "other"))
          assertEqual "first group has priority" (Just (1 :: Integer)) (getModelValue "x" r)

        -- Members of the same group must share the optimum of the heavier goal.
        goals a b = do x <- sInteger "x"
                       maximize "highest" x
                       constrain $ x .>= 0 .&& x .<= 5
                       assertWithPenalty "one"   (x .== 1) (Penalty 1 (Just a))
                       assertWithPenalty "two"   (x .== 2) (Penalty 3 (Just b))
                       assertWithPenalty "three" (x .== 3) DefaultPenalty
                       pure x

        independent a b = optimize Independent (void (goals a b)) >>= check

        check (IndependentResult ms) = assertEqual "independent optima"
                                         [("highest", Just 5), ("one", Just 2), ("two", Just 2), ("three", Just 3)]
                                         [(n, getModelValue "x" m :: Maybe Integer) | (n, m) <- ms]
        check r                      = assertFailure (show r)

assertWithPenalty1 :: ConstraintSet
assertWithPenalty1 = do
                 x <- sInteger "x"
                 y <- sInteger "y"

                 let a1 = x .> 0
                     a2 = x .< y
                     a3 = x+y .<= 0

                 constrain $ a1 .== a3
                 constrain $ a3 .|| a2

                 assertWithPenalty "as1" a3        (Penalty  3 Nothing)
                 assertWithPenalty "as2" (sNot a3) (Penalty  5 Nothing)
                 assertWithPenalty "as3" (sNot a1) (Penalty 10 Nothing)
                 assertWithPenalty "as4" (sNot a2) (Penalty  3 Nothing)

assertWithPenalty2 :: ConstraintSet
assertWithPenalty2 = do
                 a1 <- sBool "a1"
                 a2 <- sBool "a2"
                 a3 <- sBool "a3"

                 assertWithPenalty "as_a1" a1                    (Penalty  0.1 Nothing)
                 assertWithPenalty "as_a2" a2                    (Penalty  1.0 Nothing)
                 assertWithPenalty "as_a3" a3                    (Penalty  1   Nothing)
                 assertWithPenalty "as_a4" (sNot a1 .|| sNot a2) (Penalty 3.2 Nothing)
