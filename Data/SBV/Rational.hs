-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Rational
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Symbolic rationals correspond to Haskell's 'Rational' type. SBV uses
-- SMT reals and requires each rational to have an integer numerator and a
-- positive integer denominator. Finding these witnesses can be expensive.
--
-- For linear comparisons in a single @sat@ or @prove@ call with Z3 or
-- cvc5, SBV can give the free rational inputs a common positive denominator.
-- For example, writing @x = n/d@ turns @1/3 < x < 2/5@ into the integer
-- comparisons @d < 3*n@ and @5*n < 2*d@. The model still gives the value
-- of @x@. Division by a nonzero rational constant works like multiplication
-- by its reciprocal. Z3 can also benefit when rounding or a conditional
-- expression leaves some comparisons over reals. With cvc5, SBV requires
-- all rational comparisons to scale and skips this optimization for rounding.
--
-- SBV uses the general encoding for interactive queries, @allSat@,
-- optimization, explicit logic choices and problems with mixed input
-- types other than booleans. Adding a constraint can change which
-- encoding SBV selects and how quickly the solver answers.
--
-- For a small polynomial equality in one rational variable with constant
-- coefficients, SBV can use the rational root theorem to help the solver.
-- For example, a rational solution to @x*x .== 2@ would have to be an
-- integer. Writing @x*x .<= 2 .&& x*x .>= 2@ instead gives the solver the
-- same problem without this hint. Such inequalities, symbolic coefficients
-- and mixed real and rational arithmetic can still time out.
--
-- For recursive datatype checks defined in the initial problem, SBV also
-- lets the solver establish rationality immediately for integers. Checks
-- introduced later in query mode use the general predicate. The effect on
-- solving time depends on the solver and its version.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE OverloadedStrings #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-orphans #-}

module Data.SBV.Rational (
    -- * Constructing rationals
      (.%)
    -- * Rounding rationals
    , sRationalToSIntegerFloor, sRationalToSIntegerCeiling, sRationalToSIntegerTruncate
    , sRationalToSIntegerRoundAway, sRationalToSIntegerRoundToEven, sRationalToSIntegerRM
    -- * Converting between rationals and reals
    , sRationalToSReal, sRealToSRational
    ) where

import qualified Data.Ratio as R

import Data.SBV.Core.AlgReals (isExactRational)
import Data.SBV.Core.Data
import Data.SBV.Core.Model
import Data.SBV.Core.Operations (svDivide)
import Data.SBV.Core.Symbolic (State(..), getRootState, UIName(..), UICodeKind(..))
import Data.SBV.SMT.SMTLibNames (sbvHiddenName)

import Control.Monad (unless)
import Data.IORef    (readIORef)

import qualified Data.Map.Strict as Map
import qualified Data.Text       as T
import Data.SBV.Utils.Numeric (roundAway)

infixl 7 .%

-- | Construct a symbolic rational from a given numerator and denominator. The denominator can be negative. If the
-- denominator is zero, then the result is unspecified: It is some rational that only depends on the numerator, about
-- which nothing else is known. (In Haskell, this is an error. Accordingly, we reject a denominator that is the literal
-- zero.) Note that it is not possible to deconstruct a rational by taking its numerator and denominator.
(.%) :: SInteger -> SInteger -> SRational
top .% bot
 | Just 0 <- unliteral bot
 = error $ unlines [ ""
                   , "*** Data.SBV: Rational with a zero denominator: " ++ show top ++ " .% 0"
                   ]
 | Just t <- unliteral top
 , Just b <- unliteral bot
 = literal $ t R.% b
 | True
 = SBV $ SVal KRational $ Right $ cache res
 where ratio = SBV $ SVal KRational $ Right $ cache construct

       construct st = do t <- sbvToSV st top
                         b <- sbvToSV st bot
                         newExpr st KRational $ SBVApp RationalConstructor [t, b]

       res st = do rm <- readIORef (runMode st)
                   case rm of
                     CodeGen -> construct st -- The target language decides what to do with a zero denominator
                     _       -> sbvToSV st $ ite (bot .== 0) (zeroDenominator top) ratio

-- | The rational we get when the denominator is zero, as a function of the numerator. This is an uninterpreted function.
zeroDenominator :: SInteger -> SRational
zeroDenominator top = SBV $ SVal KRational $ Right $ cache res
  where res st = do t  <- sbvToSV st top
                    op <- newUninterpreted st (UIInternal (sbvHiddenName "zeroDenominator")) Nothing (SBVType [KUnbounded, KRational]) (UINone True)
                    newExpr st KRational (SBVApp op [t])

-- | Convert an SRational to an SInteger, @floor@ version. That is, it computes
-- the largest integer @n@ that satisfies @(n .% 1) <= r@.
--
-- For instance, @1.3@ will be @1@, but @-1.3@ will be @-2@.
--
-- See 'sRationalToSIntegerRM' to select the rounding mode with a symbolic 'SRoundingMode'.
sRationalToSIntegerFloor :: SRational -> SInteger
sRationalToSIntegerFloor x
  | Just i <- unliteral x
  = literal $ floor i
  | True
  = SBV $ SVal KUnbounded $ Right $ cache res
  where res st = do xv <- sbvToSV st x
                    newExpr st KUnbounded (SBVApp (KindCast KRational KUnbounded) [xv])

-- | Convert an SRational to an SInteger, @ceiling@ version. That is, it
-- computes the smallest integer @n@ that satisfies @r <= (n .% 1)@.
--
-- For instance, @1.3@ will be @2@, but @-1.3@ will be @-1@.
--
-- See 'sRationalToSIntegerRM' to select the rounding mode with a symbolic 'SRoundingMode'.
sRationalToSIntegerCeiling :: SRational -> SInteger
sRationalToSIntegerCeiling x
  | Just i <- unliteral x
  = literal $ ceiling i
  | True
  = - (sRationalToSIntegerFloor (- x))

-- | Convert an SRational to an SInteger, truncating version. Truncate simply
-- chops off the fractional part, essentially rounding towards zero.
--
-- For instance, @1.3@ will be @1@, and @-1.3@ will be @-1@.
--
-- See 'sRationalToSIntegerRM' to select the rounding mode with a symbolic 'SRoundingMode'.
sRationalToSIntegerTruncate :: SRational -> SInteger
sRationalToSIntegerTruncate x
  | Just i <- unliteral x
  = literal $ truncate i
  | True
  = ite (x .>= 0) (sRationalToSIntegerFloor x) (sRationalToSIntegerCeiling x)

-- | Convert an SRational to an SInteger by converting to the nearest integer.
-- If there is a tie (i.e., if the fractional component of the SRational is
-- equal to 0.5), then round away from zero.
--
-- For instance:
--
-- * @1.3@ will be @1@
-- * @1.5@ will be @2@ (because @abs 1 < abs 2@)
-- * @1.7@ will be @2@
-- * @2.3@ will be @2@
-- * @2.5@ will be @3@ (because @abs 2 < abs 3@)
-- * @2.7@ will be @3@
-- * @-1.3@ will be @-1@
-- * @-1.5@ will be @-2@ (because @abs (-1) < abs (-2)@)
-- * @-1.7@ will be @-2@
-- * @-2.3@ will be @-2@
-- * @-2.5@ will be @-3@ (because @abs (-2) < abs (-3)@)
-- * @-2.7@ will be @-3@
--
-- See 'sRationalToSIntegerRM' to select the rounding mode with a symbolic 'SRoundingMode'.
sRationalToSIntegerRoundAway :: SRational -> SInteger
sRationalToSIntegerRoundAway x
  | Just i <- unliteral x
  = literal $ roundAway i
  | True
  = ite
      (x .>= 0)
      (sRationalToSIntegerFloor   (x + half))
      (sRationalToSIntegerCeiling (x - half))
  where
    half :: SRational
    half = 0.5

-- | Convert an SRational to an SInteger by converting to the nearest integer.
-- If there is a tie (i.e., if the fractional component of the SRational is
-- equal to 0.5), then round to the nearest even integer.
--
-- For instance:
--
-- * @1.3@ will be @1@
-- * @1.5@ will be @2@ (because @2@ is even)
-- * @1.7@ will be @2@
-- * @2.3@ will be @2@
-- * @2.5@ will be @2@ (because @2@ is even)
-- * @2.7@ will be @3@
-- * @-1.3@ will be @-1@
-- * @-1.5@ will be @-2@ (because @-2@ is even)
-- * @-1.7@ will be @-2@
-- * @-2.3@ will be @-2@
-- * @-2.5@ will be @-2@ (because @-2@ is even)
-- * @-2.7@ will be @-3@
--
-- See 'sRationalToSIntegerRM' to select the rounding mode with a symbolic 'SRoundingMode'.
sRationalToSIntegerRoundToEven :: SRational -> SInteger
sRationalToSIntegerRoundToEven x
  | Just i <- unliteral x
  = literal $ round i
  | True
  = ite (diff .< half) lo $
    ite (diff .> half) hi $
    ite (sDivides 2 lo) lo hi
  where
    half :: SRational
    half = 0.5

    lo, hi :: SInteger
    lo = sRationalToSIntegerFloor x
    hi = lo+1

    diff :: SRational
    diff = x - (lo .% 1)

-- | Convert an 'SRational' to an 'SInteger' according to the supplied
-- 'SRoundingMode'. This dispatches to 'sRationalToSIntegerRoundToEven',
-- 'sRationalToSIntegerRoundAway', 'sRationalToSIntegerCeiling',
-- 'sRationalToSIntegerFloor', and 'sRationalToSIntegerTruncate' for the
-- round-nearest-even, round-nearest-away, round-toward-positive,
-- round-toward-negative, and round-toward-zero modes respectively.
--
-- Note that we re-use the 'SRoundingMode' type here, even though
-- 'SRoundingMode' is normally associated with floating-point operations. The
-- floating-point resemblance is superficial, as this function does not use any
-- floating-point functionality behind the scenes.
sRationalToSIntegerRM :: SRoundingMode -> SRational -> SInteger
sRationalToSIntegerRM rm x =
  sCaseRoundingMode
    (sRationalToSIntegerRoundToEven x)
    (sRationalToSIntegerRoundAway x)
    (sRationalToSIntegerCeiling x)
    (sRationalToSIntegerFloor x)
    (sRationalToSIntegerTruncate x)
    rm

-- | Convert an 'SRational' to an 'SReal'. This conversion is always exact.
sRationalToSReal :: SRational -> SReal
sRationalToSReal x
  | Just r <- unliteral x
  = literal (fromRational r)
  | True
  = SBV $ SVal KReal $ Right $ cache res
  where res st = do rm <- readIORef (runMode st)
                    case rm of
                      -- In code generation the real might be mapped to a floating-point type, so we do the division
                      -- over the reals, on the canonical numerator and the denominator of the rational.
                      CodeGen -> sbvToSV st (sFromIntegral (part "sbv.rat.numerator") / sFromIntegral (part "sbv.rat.denominator") :: SReal)
                      _       -> do xv <- sbvToSV st x
                                    newExpr st KReal (SBVApp (KindCast KRational KReal) [xv])

        -- The numerator and the denominator. These are only available in generated code.
        part :: T.Text -> SInteger
        part nm = SBV $ SVal KUnbounded $ Right $ cache $ \st -> do xv <- sbvToSV st x
                                                                    newExpr st KUnbounded $ SBVApp (Uninterpreted nm) [xv]

-- | Convert an 'SReal' to an 'SRational'. If the real is rational, i.e., the ratio of two integers, then the
-- result is exactly that value: No precision is lost. Otherwise the result is unspecified: It is some rational
-- about which nothing is known, except that the conversion is a function, i.e., equal reals are converted to
-- equal rationals. In other words, the conversion is characterized by:
--
-- @
--     sRealToSRational (sRationalToSReal q) .== q
-- @
--
-- for all rationals @q@. Note that this means the equality @sRationalToSReal (sRealToSRational x) .== x@ holds
-- precisely when @x@ is rational, and it can be used to state that fact.
sRealToSRational :: SReal -> SRational
sRealToSRational x
  | Just v <- unliteral x, isExactRational v
  = literal (toRational v)
  | True
  = SBV $ SVal KRational $ Right $ cache res
  where res st = do let root = getRootState st

                    -- If this is the first time we are using the conversion, state what we know about it. Note that
                    -- this is a closed formula, and it goes to the top-level, no matter where we are.
                    known <- (realToRationalName `Map.member`) <$> readIORef (rUIMap root)
                    unless known $ do
                       let leftInverse = quantifiedBool $ \(Forall q) -> realToRational (sRationalToSReal q) .== q

                       _ <- sbvToSV root (realToRational 0)
                       definingConstraint root (unSBV leftInverse)

                    sbvToSV st (realToRational x)

-- | The name of the function that converts reals to rationals.
realToRationalName :: String
realToRationalName = sbvHiddenName "realToRational"

-- | The function that converts reals to rationals, for the solver. This is an uninterpreted function; what we
-- know about it is asserted separately, see 'sRealToSRational'.
realToRational :: SReal -> SRational
realToRational x = SBV $ SVal KRational $ Right $ cache res
  where res st = do xv <- sbvToSV st x
                    op <- newUninterpreted st (UIInternal realToRationalName) Nothing (SBVType [KReal, KRational]) (UINone True)
                    newExpr st KRational (SBVApp op [xv])

-- | Fractional instance for SRational. If the divisor is zero, then the result is unspecified: It is some rational that only
-- depends on the dividend, about which nothing else is known. (In Haskell, this is an error. Accordingly, we reject a divisor
-- that is the literal zero.)
--
-- We mark this @OVERLAPPING@ as it takes precedence over the generic instance in "Data.SBV.Core.Model".
instance {-# OVERLAPPING #-} Fractional SRational where
  fromRational = literal . fromRational

  a / b
   | Just 0 <- unliteral b
   = error $ unlines [ ""
                     , "*** Data.SBV: Rational division by zero: " ++ show a ++ " / 0"
                     ]
   | Just x <- unliteral a
   , Just y <- unliteral b
   = literal $ x / y
   | True
   = SBV $ SVal KRational $ Right $ cache res
   where quotient = SBV (svDivide (unSBV a) (unSBV b)) :: SRational

         res st = do rm <- readIORef (runMode st)
                     case rm of
                       CodeGen -> sbvToSV st quotient -- The target language decides what to do with a zero divisor
                       _       -> sbvToSV st $ ite (b .== 0) (divisionByZero a) quotient

-- | The rational we get when the divisor is zero, as a function of the dividend. This is an uninterpreted function.
divisionByZero :: SRational -> SRational
divisionByZero a = SBV $ SVal KRational $ Right $ cache res
  where res st = do av <- sbvToSV st a
                    op <- newUninterpreted st (UIInternal (sbvHiddenName "rationalDivisionByZero")) Nothing (SBVType [KRational, KRational]) (UINone True)
                    newExpr st KRational (SBVApp op [av])
