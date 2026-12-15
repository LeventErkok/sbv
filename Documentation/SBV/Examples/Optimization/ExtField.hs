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
-- >>> :{
-- do results <- optIndependent problem
--    let report (name, r) = (name, getModelObjectiveValue name r, getModelValue "z" r :: Maybe AlgReal)
--    mapM_ (print . report) results
-- :}
-- ("one-x",Just oo :: Integer,Nothing)
-- ("min_y",Just 7.0 :: Real,Just 5.0)
-- ("min_z",Just 5.0 :: Real,Just 5.0)
problem :: ConstraintSet
problem = do x <- sInteger "x"
             y <- sReal "y"
             z <- sReal "z"

             maximize "one-x" $ 1 - x

             constrain $ y .>= 0 .&& z .>= 5
             minimize "min_y" $ 2+y+z

             minimize "min_z" z
