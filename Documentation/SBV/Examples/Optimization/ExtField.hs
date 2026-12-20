-----------------------------------------------------------------------------
-- |
-- Module    : Documentation.SBV.Examples.Optimization.ExtField
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Demonstrates the extension field (@oo@/@epsilon@) optimization results.
-----------------------------------------------------------------------------

{-# LANGUAGE CPP #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Documentation.SBV.Examples.Optimization.ExtField where

import Data.SBV

#ifdef DOCTEST
-- $setup
-- >>> import Data.SBV
#endif

-- | Maximizing @1 - x@ has no finite solution. The other two goals
-- both attain their minima at @z = 5@. With 'Independent', we can
-- read @z@ from those two models even though the first goal is unbounded.
--
-- >>> optimize Independent problem
-- Objective "one-x": Optimal in an extension field:
--   one-x = oo :: Integer
-- Objective "min_y": Optimal model:
--   x     =   0 :: Integer
--   y     = 0.0 :: Real
--   z     = 5.0 :: Real
--   one-x =   1 :: Integer
--   min_y = 7.0 :: Real
--   min_z = 5.0 :: Real
-- Objective "min_z": Optimal model:
--   x     =   0 :: Integer
--   y     = 1.0 :: Real
--   z     = 5.0 :: Real
--   one-x =   1 :: Integer
--   min_y = 8.0 :: Real
--   min_z = 5.0 :: Real
--
-- The last model minimizes only @z@, so Z3 can choose any nonnegative
-- @y@. Here it chose @y = 1@, giving @min_y = 2 + 1 + 5 = 8@.
problem :: ConstraintSet
problem = do x <- sInteger "x"
             y <- sReal "y"
             z <- sReal "z"

             maximize "one-x" $ 1 - x

             constrain $ y .>= 0 .&& z .>= 5
             minimize "min_y" $ 2+y+z

             minimize "min_z" z
