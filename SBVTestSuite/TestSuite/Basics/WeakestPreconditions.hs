-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.WeakestPreconditions
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Tests for termination measures in the weakest-precondition tool.
-----------------------------------------------------------------------------

{-# LANGUAGE DeriveAnyClass        #-}
{-# LANGUAGE DeriveGeneric         #-}
{-# LANGUAGE DeriveTraversable     #-}
{-# LANGUAGE FlexibleInstances     #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE NamedFieldPuns        #-}
{-# LANGUAGE TypeFamilies          #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.WeakestPreconditions(tests) where

import Utils.SBVTestFramework

import Data.SBV.Tools.WeakestPreconditions

import GHC.Generics (Generic)

-- | State: Two counters.
data S a = S { i :: a, j :: a }
         deriving (Show, Generic, Mergeable, Traversable, Functor, Foldable)

instance Queriable IO (S SInteger) where
  type QueryResult (S SInteger) = S Integer
  create = S <$> freshVar_ <*> freshVar_

-- | A loop that never terminates, with a measure that keeps decreasing lexicographically
-- only because its second component is unbounded below. Since the post-condition is false,
-- accepting this measure amounts to proving false. This used to be reported as totally correct.
unboundedBelow :: Program (S SInteger)
unboundedBelow = Program { setup         = pure ()
                         , precondition  = const sTrue
                         , program       = While "loop"
                                                 (const sTrue)
                                                 (Just (\S{i} -> [1, negate i]))
                                                 (const sTrue)
                                                 (Assign $ \st@S{i} -> st{i = i + 1})
                         , postcondition = const sFalse
                         , stability     = []
                         }

-- | A loop that does terminate, and needs a lexicographic measure: Count @j@ down, and
-- each time it hits zero, decrement @i@ and reset @j@. This must remain provable.
countDown :: Program (S SInteger)
countDown = Program { setup         = pure ()
                    , precondition  = inv
                    , program       = While "loop"
                                            inv
                                            (Just (\S{i, j} -> [i, j]))
                                            (\S{i, j} -> i .> 0 .|| j .> 0)
                                            (If (\S{j} -> j .> 0)
                                                (Assign $ \st@S{j} -> st{j = j - 1})
                                                (Assign $ \st@S{i} -> st{i = i - 1, j = 10}))
                    , postcondition = \S{i, j} -> i .== 0 .&& j .== 0
                    , stability     = []
                    }
  where inv S{i, j} = i .>= 0 .&& j .>= 0

-- Test suite
tests :: TestTree
tests = testGroup "Basics.WeakestPreconditions"
   [ goldenString "wp_measureUnboundedBelow" $ show <$> wpProveWith defaultWPCfg{wpSolver = z3} unboundedBelow
   , goldenString "wp_measureLexicographic"  $ show <$> wpProveWith defaultWPCfg{wpSolver = z3} countDown
   ]
