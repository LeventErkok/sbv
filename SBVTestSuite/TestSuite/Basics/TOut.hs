-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.TOut
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test the basic timeout mechanism
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.TOut(tests)  where

import Documentation.SBV.Examples.Puzzles.Euler185

import Utils.SBVTestFramework

-- Test suite
tests :: TestTree
tests =
  testGroup "Basics.timeout"
    -- Z3 5.5.0 can solve the puzzle within the old one-second budget.
    [ goldenVsStringShow "timeout1" $ sat $ setTimeOut 10 >> euler185
    ]
