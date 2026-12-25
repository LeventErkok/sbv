-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.CaseCoverage
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Exhaustive nested patterns should not introduce a free SMT constant.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE QuasiQuotes       #-}
{-# LANGUAGE TemplateHaskell   #-}
{-# LANGUAGE TypeApplications  #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.CaseCoverage (tests) where

import Data.List (isInfixOf)
import Data.SBV.Tuple (tuple)
import Test.Tasty.HUnit (assertBool)
import Utils.SBVTestFramework

data Packet = Packet Integer [Integer] deriving Show
data Choice = Plain | Extra Integer deriving Show

mkSymbolic [''Packet, ''Choice]

tests :: TestTree
tests = testGroup "Basics.CaseCoverage"
  [ complete "Maybe in a tuple" optional
  , complete "list in a single-constructor ADT" packet
  , complete "Either and user constructors" choice
  , complete "wildcards cover the remaining pairs" mixed
  , goldenVsStringShow "sCaseExhaustive" $ allSatWith z3{allSatMaxModelCount = Just 4} fixed
  , testCase "cvc5 reads the tuple model" $ do
      result <- satWith cvc5 fixed
      assertBool (show result) (modelExists result)
  , testCase "nested pattern leaves a constructor unmatched" $
      assertIsSat $ partial (tuple (literal (Right Plain :: Either Integer Choice), 3)) .== 42
  , testCase "guarded constructor leaves a value unmatched" $
      assertIsSat $ guarded (tuple (literal (Just 2), 3)) .== 42
  ]
  where complete :: SymVal a => String -> (SBV a -> SInteger) -> TestTree
        complete desc f = testCase desc $ do
          smt <- generateSMTBenchmarkSat $ \p -> f p .== 5
          assertBool smt $ not ("unmatched_sCase" `isInfixOf` smt)

        fixed :: STuple (Maybe Integer) Integer -> SBool
        fixed p = p .== literal (Just 2, 3) .&& optional p .== 5

        optional :: STuple (Maybe Integer) Integer -> SInteger
        optional p = [sCase| p of
                         (Just x,  y) -> x + y
                         (Nothing, y) -> y |]

        packet :: SPacket -> SInteger
        packet p = [sCase| p of
                        Packet k []      -> k
                        Packet k (_ : _) -> k + 1 |]

        choice :: STuple (Either Integer Choice) Integer -> SInteger
        choice p = [sCase| p of
                        (Left x,          y) -> x + y
                        (Right Plain,     y) -> y
                        (Right (Extra x), y) -> x - y |]

        mixed :: STuple (Maybe Integer) Bool -> SInteger
        mixed p = [sCase| p of
                       (Nothing, _)    -> 0
                       (_, False)      -> 1
                       (Just x, True)  -> x |]

        partial :: STuple (Either Integer Choice) Integer -> SInteger
        partial p = [sCase| p of
                         (Left x,          y) -> x + y
                         (Right (Extra x), y) -> x - y |]

        guarded :: STuple (Maybe Integer) Integer -> SInteger
        guarded p = [sCase| p of
                         (Just x,  y) | x .< 2 -> x + y
                         (Nothing, y)          -> y |]
