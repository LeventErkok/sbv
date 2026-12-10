-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Rational
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Soundness of rationals. Rationals used to be pairs of integers for the solver, not
-- kept in lowest terms, which led to wrong answers: Equal rationals were not interchangeable,
-- and the constructor did not handle negative or zero denominators. Each test notes what the
-- right answer is.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Rational(tests) where

import Utils.SBVTestFramework

import Data.SBV.Tuple (tuple)
import Data.SBV.TP    (runTP, lemma)
import qualified Data.SBV.List as L

import Control.Exception (try, SomeException)

-- | Run the action, record the result or the exception.
record :: Show a => TestName -> IO a -> TestTree
record nm act = goldenString nm $ do
   res <- try act
   pure $ case res of
            Left (e :: SomeException) -> "EXCEPTION:\n" ++ show e ++ "\n"
            Right r                   -> "RESULT: "     ++ show r ++ "\n"

-- | Real to rational and back
rt :: SReal -> SReal
rt = sRationalToSReal . sRealToSRational

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Rational"
   [ -- Equal rationals must be interchangeable: In a list, in a tuple, as an argument to a function, as an index. All theorems.
     record "rational_congruenceList"  $ prove $ \(p :: SRational) q -> p .== q .=> L.singleton p .== L.singleton q
   , record "rational_congruenceTuple" $ prove $ \(p :: SRational) q -> p .== q .=> tuple (p, 0 :: SInteger) .== tuple (q, 0)
   , record "rational_congruenceFun"   $ prove $ \(p :: SRational) q -> let f :: SRational -> SInteger
                                                                            f = uninterpret "f"
                                                                        in p .== q .=> f p .== f q
   , record "rational_congruenceArray" $ prove $ \(p :: SRational) q (a :: SArray Rational Integer) -> p .== q .=> readArray a p .== readArray a q

     -- The value of 1 % (-1) is -1, so the first one is not a theorem, and the second one is.
   , record "rational_negativeDenominator1" $ prove $ \(d :: SInteger) -> d .== -1 .=> (1 .% d) .>= 0
   , record "rational_negativeDenominator2" $ prove $ \(d :: SInteger) -> d .== -1 .=> (1 .% d) .== (-1) .% 1

     -- No value is equal to both 1 and 2, whatever the denominator is: Unsatisfiable.
   , record "rational_zeroDenominator"      $ sat   $ \(d :: SInteger) -> (0 .% d) .== 1 .&& (0 .% d) .== 2

     -- A zero denominator that we can see is an error, as in Haskell
   , record "rational_zeroDenominatorConstant" $ prove $ \(n :: SInteger) -> (n .% 0) .== (n .% 0)

     -- Likewise for division: The result of dividing by zero is unspecified, but it is a single value.
   , record "rational_divisionByZero1"        $ sat   $ \(p :: SRational) (q :: SRational) -> q .== 0 .&& p / q .== 1 .&& p / q .== 2
   , record "rational_divisionByZero2"        $ prove $ \(p :: SRational) (q :: SRational) -> q .== 0 .=> p / q .== 0
   , record "rational_divisionByZeroConstant" $ prove $ \(p :: SRational) -> p / 0 .== p / 0
   , record "rational_division"               $ prove $ \(p :: SRational) (q :: SRational) -> q ./= 0 .=> (p / q) * q .== p

     -- Converting a real to a rational must not assume that the real is rational. So, the following is not a theorem:
     -- The second conjunct says x is rational, and that is not the case if b is false. The solver cannot decide this,
     -- so we put a time limit: The point is that it is not proven.
   , record "rational_conversionAssumes" $ prove $ do
                 setTimeOut 2000
                 x <- sReal "x"
                 b <- sBool "b"
                 let v = ite b (rt x) x
                 pure $ v .== x .&& quantifiedBool (\(Exists (q :: SRational)) -> sRationalToSReal q .== x)

     -- Going from a rational to a real and back is the identity: Theorem.
   , record "rational_roundTrip" $ prove $ \(q :: SRational) -> sRealToSRational (sRationalToSReal q) .== q

     -- Same, in TP. Note that the conversion is under a quantifier here, which used to be rejected with an internal error.
   , record "rational_roundTripTP" $ fmap (takeWhile (/= ' ') . show) $ runTP $ lemma "roundTrip" (\(Forall @"q" q) -> sRealToSRational (sRationalToSReal q) .== q) []

     -- The conversion is a function: Theorem.
   , record "rational_conversionFunction" $ prove $ \(x :: SReal) y -> x .== y .=> sRealToSRational x .== sRealToSRational y
   ]
