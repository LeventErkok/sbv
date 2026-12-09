-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.NameCapture
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- User given names that coincide with the names SBV generates for bound variables.
-- Such a name would be captured by the binder, changing the meaning of the formula.
-- Each test here used to prove a false statement; they must all be rejected.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.NameCapture(tests) where

import Utils.SBVTestFramework

import Prelude hiding (map)
import Data.SBV.List (map)

import Control.Exception (try, SomeException)

-- | Run a proof, the gold file should show it being rejected.
capture :: Provable a => TestName -> a -> TestTree
capture nm p = goldenString nm $ do
   res <- try (proveWith z3 p)
   pure $ case res of
            Left (e :: SomeException) -> "REJECTED:\n" ++ show e ++ "\n"
            Right r                   -> "RESULT: "    ++ show r ++ "\n"

-- | An uninterpreted constant with the given name
c :: String -> SInteger
c = uninterpret

-- Test suite
tests :: TestTree
tests = testGroup "Basics.NameCapture"
   [ -- Every integer equals the constant: The constant has the name of the quantified variable.
     capture "nameCapture_quantifier"     $ quantifiedBool (\(Forall @"x" x) -> x .== c "l1_s0")

     -- Same, the name coming with its own bars
   , capture "nameCapture_quantifierBars" $ quantifiedBool (\(Forall @"x" x) -> x .== c "|l1_s0|")

     -- Nested quantifiers: The constant has the name of the inner variable
   , capture "nameCapture_nested"         $ quantifiedBool (\(Forall @"x" (x :: SInteger)) (Forall @"y" y) -> x .== x .&& y .== c "l2_s0")

     -- A function that adds a constant to its argument doubles it: The constant has the name of the parameter.
   , capture "nameCapture_function"       $ let f :: SInteger -> SInteger
                                                f = smtFunction "nameCaptureF" (\x -> x + c "l1_s0")
                                            in \x -> f x .== 2 * x

     -- Same, in a lambda
   , capture "nameCapture_lambda"         $ \(xs :: SList Integer) -> map (+ c "l1_s0") xs .== map (\(x :: SInteger) -> 2 * x) xs

     -- Names of the other bound variables SBV generates
   , capture "nameCapture_args"           $ \(x :: SInteger) -> x .== x .|| c "args0" .== 0
   , capture "nameCapture_top"            $ \(x :: SInteger) -> x .== x .|| c "s0"    .== 0
   ]
