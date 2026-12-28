-----------------------------------------------------------------------------
-- |
-- Module    : Documentation.SBV.Examples.Queries.Abducts
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Demonstrates extraction of abducts via queries.
--
-- N.B. Abducts are only supported by cvc5 currently.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module Documentation.SBV.Examples.Queries.Abducts where

import Data.SBV
import Data.SBV.Control

-- | Abduct extraction example. We have the constraint @x >= 0@
-- and we want to make @x + y >= 2@. We have:
--
-- >>> example
-- Got: (define-fun abd () Bool (= y 2))
-- Got: (define-fun abd () Bool (and (= y 1) (= y x)))
-- Got: (define-fun abd () Bool (and (= x 2) (= y 1)))
-- Got: (define-fun abd () Bool (and (<= 1 x) (= y 1)))
--
-- Adding any of these constraints ensures @x + y >= 2@.
example :: IO ()
example = runSMTWith cvc5 $ do

       setOption $ ProduceAbducts True

       x <- sInteger "x"
       y <- sInteger "y"

       constrain $ x .>= 0

       query $ do abd <- getAbduct Nothing "abd" $ x + y .>= 2
                  io $ putStrLn $ "Got: " ++ abd

                  let next = getAbductNext >>= io . putStrLn . ("Got: " ++)

                  -- Get and display a couple of abducts
                  next
                  next
                  next
