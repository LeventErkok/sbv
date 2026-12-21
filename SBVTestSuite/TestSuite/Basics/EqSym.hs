-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.BasicTests
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test suite for Examples.Basics.EqSym
-----------------------------------------------------------------------------

{-# LANGUAGE DeriveAnyClass      #-}
{-# LANGUAGE DeriveGeneric       #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.EqSym(tests) where

import Utils.SBVTestFramework

import Control.Monad (void)
import GHC.Generics
import Test.Tasty.HUnit (assertEqual)

-- Test suite
tests :: TestTree
tests = testGroup "Basics.EqSym"
   [ goldenCapturedIO "check1" $ \rf -> void (isTheoremWith z3{verbose=True, redirectVerbose=Just rf} check1)
   , goldenCapturedIO "check2" $ \rf -> void (isTheoremWith z3{verbose=True, redirectVerbose=Just rf} check2)
   , distinctExceptConcrete
   , distinctExceptSymbolic
   , maybeStrongEquality
   , genericStrongEquality
   ]

-- These should fold to literal booleans without a solver.
distinctExceptConcrete :: TestTree
distinctExceptConcrete = testGroup "distinctExceptConcrete"
   [ check "ignored duplicate"     [1, 2, 1]    [1]    True
   , check "empty exception list"  [1, 1]       []     False
   , check "unignored duplicate"   [1, 2, 2]    [1]    False
   , check "all values ignored"    [1, 2, 1, 2] [1, 2] True
   , check "both kinds of repeat"  [1, 2, 1, 2] [1]    False
   ]
   where check labelText xs ignored expected = testCase labelText $
           assertEqual "distinctExcept" (Just expected) (unliteral (distinctExcept (xs :: [SInteger]) ignored))

distinctExceptSymbolic :: TestTree
distinctExceptSymbolic = testGroup "distinctExceptSymbolic"
   [ testCase "signed zeros" $ assertIsThm $ \(x :: SFloat) y ->
        (x .=== 0 .&& y .=== -0) .=> sNot (distinctExcept [x, y] [1])
   , testCase "repeated NaN" $ assertIsThm $ \(x :: SDouble) ->
        fpIsNaN x .=> distinctExcept [x, x] [1]
   , testCase "empty exception list" $ assertIsThm $ \(x :: SFPHalf) y ->
        distinctExcept [x, y] [] .== distinct [x, y]
   , testCase "ignore either zero" $ assertIsThm $ \(x :: SFloat) ->
        fpIsZero x .=> distinctExcept [x, x, 0, -0] [-0]
   , testCase "symbolic exception" $ assertIsThm $ \(x :: SDouble) y ->
        distinctExcept [x, y, x] [y] .== (fpIsNaN x .|| x .== y)
   , testCase "integer exception" $ assertIsThm $ \(x :: SInteger) y ->
        distinctExcept [x, y, x] [y] .== (x .== y)
   ]

checkEquality :: EqSymbolic a => TestName -> a -> a -> Bool -> Bool -> TestTree
checkEquality labelText x y ordinary strong = testCase labelText $ do
   assertEqual ".=="  (Just ordinary)     (unliteral (x .== y))
   assertEqual ".===" (Just strong)       (unliteral (x .=== y))
   assertEqual "./==" (Just (not strong)) (unliteral (x ./== y))

maybeStrongEquality :: TestTree
maybeStrongEquality = testGroup "maybeStrongEquality"
   [ check "NaN"           (Just sNaN) (Just sNaN) False True
   , check "signed zeros"  (Just 0)    (Just (-0)) True  False
   , check "both Nothing"  Nothing     Nothing     True  True
   , check "Nothing/Just"  Nothing     (Just 0)    False False
   , check "Just/Nothing"  (Just 0)    Nothing     False False
   , testCase "symbolic payloads" $ assertIsThm $ \(x :: SDouble) y ->
        (Just x .=== Just y) .== (x .=== y)
   ]
   where check labelText (x :: Maybe SFloat) = checkEquality labelText x

data Box = Box SFloat | Pair Box SDouble | Empty
         deriving (Generic, EqSymbolic)

-- Without Generic, explicitly reuse ordinary equality for both comparisons.
newtype Manual = Manual SFloat

instance EqSymbolic Manual where
  Manual x .== Manual y = x .== y
  (.===)                = (.==)

-- A custom (.==) does not affect the generic default for (.===).
data ById = ById SInteger SInteger deriving Generic

instance EqSymbolic ById where
  ById i _ .== ById j _ = i .== j

genericStrongEquality :: TestTree
genericStrongEquality = testGroup "genericStrongEquality"
   [ checkEquality "NaN"             (Box sNaN)    (Box sNaN)    False True
   , checkEquality "signed zeros"    (Box 0)       (Box (-0))    True  False
   , checkEquality "different tags"  (Box 0)       Empty         False False
   , checkEquality "nullary"         Empty         Empty         True  True
   , checkEquality "explicit reuse"  (Manual sNaN) (Manual sNaN) False False
   , checkEquality "custom equality" (ById 42 100) (ById 42 200) True  False
   , testCase "nested symbolic fields" $ assertIsThm $ \x y u v ->
        (Pair (Box x) u .=== Pair (Box y) v) .== (x .=== y .&& u .=== v)
   ]

data F = A SWord8 SWord16
       | B SBool
       deriving (Generic, EqSymbolic)

newF :: Symbolic F
newF = A <$> free_ <*> free_

check1 :: Predicate
check1 = do x <- newF
            y <- newF
            pure $ x .== y

check2 :: Predicate
check2 = do x <- newF
            pure $ x ./= x
