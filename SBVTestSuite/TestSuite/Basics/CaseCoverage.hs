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

import Data.Data (Data, cast, gmapQ)
import Data.List (isInfixOf)
import qualified Language.Haskell.TH as TH
import Language.Haskell.TH.Quote (quoteExp)
import qualified Data.Map.Strict as Map
import Data.SBV.Tuple (tuple)
import Test.Tasty.HUnit (assertBool)
import Utils.SBVTestFramework hiding (STuple2, sTrue)

data Packet = Packet Integer [Integer] deriving Show
data Choice = Plain | Extra Integer deriving Show

data Tuple2 = Single Integer | Missing deriving Show

mkSymbolic [''Packet, ''Choice, ''Tuple2]

-- A user type named Tuple2 is not a pair.
unwrap :: STuple2 -> SInteger
unwrap t = [sCase| t of
                     Single x -> x
                     Missing  -> 0 |]

-- Inspect the splice, since the solver may share identical subterms later.
scrutineeUses :: [Int]
scrutineeUses = $(do
  let count :: Data a => a -> Int
      count x | Just (TH.VarE n) <- cast x, TH.nameBase n == "sample" = 1
              | True                                                  = sum (gmapQ count x)
      uses q = do e <- quoteExp q "sample x of { Just v | v .> 0 -> v; _ -> 0 }"
                  pure $ TH.LitE $ TH.IntegerL $ toInteger $ count e
  TH.ListE <$> mapM uses [sCase, pCase])

tests :: TestTree
tests = testGroup "Basics.CaseCoverage"
  [ testCase "user Tuple2" $ assertIsThm $ \x -> unwrap (sSingle x) .== x
  , testCase "guard shadowing sTrue" $ assertIsThm $ \m ->
      [sCase| m of
                Just sTrue | sTrue -> 1
                _                  -> 0 |] .== ite (m .== literal (Just True)) 1 (0 :: SInteger)
  , testCase "single scrutinee" $ scrutineeUses == [1, 1] @? show scrutineeUses
  , complete "Maybe in a tuple" optional
  , complete "list in a single-constructor ADT" packet
  , complete "Either and user constructors" choice
  , complete "wildcards cover the remaining pairs" mixed
  , complete "nested Either inside Maybe" nested
  , goldenVsStringShow "sCaseGuardedModel" $ sat guardedModel
  , testGroup "hidden fallback" [fallback "z3" z3, fallback "cvc5" cvc5]
  , testCase "unmatched values remain free" $ do
      let f m = guardedMaybe m .== 42
      assertIsSat $ f (literal (Just 2))
      assertIsSat $ sNot (f (literal (Just 2)))
      r <- satWith z3{validateModel = True} $ f (literal (Just 2))
      assertBool (show r) $ modelExists r && Map.null (getModelDictionary r)
  , goldenVsStringShow "sCaseExhaustive" $ allSatWith z3{allSatMaxModelCount = Just 4} fixed
  , testCase "cvc5 reads the tuple model" $ do
      result <- satWith cvc5 fixed
      assertBool (show result) (modelExists result)
  , testCase "nested pattern leaves a constructor unmatched" $
      assertIsSat $ partial (tuple (literal (Right Plain :: Either Integer Choice), 3)) .== 42
  , testCase "guarded constructor leaves a value unmatched" $
      assertIsSat $ guarded (tuple (literal (Just 2), 3)) .== 42
  ]
  where fallback nm cfg = testCase nm $ do
          r <- allSatWith cfg{allSatMaxModelCount = Just 4} guardedModel
          assertBool (show r) $ not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r)
          case allSatResults r of
            [m] -> do Map.keys (getModelDictionary m) == ["m"] @? show r
                      getModelValue "m" m == Just (Just (1 :: Word8)) @? show r
            _   -> assertFailure (show r)

        guardedModel = do m <- free "m"
                          pure $ m .== literal (Just 1) .&& guardedMaybe m .== 1

        guardedMaybe :: SMaybe Word8 -> SWord8
        guardedMaybe m = [sCase| m of
                                Just y | y .< 2 -> y
                                Just y | y .> 2 -> y
                                Nothing         -> 0 |]

        nested :: SMaybe (Either Integer Integer) -> SInteger
        nested m = [sCase| m of
                          Just (Left x)  -> x
                          Just (Right y) -> y + 100
                          Nothing        -> -1 |]

        complete :: SymVal a => String -> (SBV a -> SInteger) -> TestTree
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
