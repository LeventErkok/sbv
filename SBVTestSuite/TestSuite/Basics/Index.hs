-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Index
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test suite for Examples.Basics.Index
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Index(tests) where

import qualified Data.SBV.Dynamic as D
import Data.SBV.Internals (SBV(..))
import Utils.SBVTestFramework

tests :: TestTree
tests =
  testGroup "Basics.Index" $
    selectBounds : selectWrap : zipWith
      mkTest
      [f x | f <- [test1, test2, test3], x <- [0..13]]
      [(0::Int)..]

-- A signed index can address every entry even when it cannot represent the table length.
selectBounds :: TestTree
selectBounds = testGroup "selectBounds"
  [ testCase "default is not universal" $
      assertIsntThm $ \(i :: SInt8) -> select (table 128) 255 i .== 255
  , testCase "entry 5 is reachable" $
      assertIsSat $ \(i :: SInt8) -> select (table 128) 255 i .== 5
  , testCase "one short" $
      assertIsThm $ \(i :: SInt8) -> select (table 127) 255 i .== ite (i .< 0 .|| i .== 127) 255 (sFromIntegral i)
  , testCase "full" $ assertIsThm (signed8 128)
  , testCase "truncated" $ assertIsThm (signed8 129)
  , testCase "full on cvc5" $ assert $ isTheoremWith cvc5 (signed8 128)
  , testCase "signed four bits" $
      assertIsThm $ \(i :: SInt 4) -> select (table 8) 255 i .== ite (i .< 0) 255 (sFromIntegral i)
  , testCase "signed one bit" $
      assertIsThm $ \(i :: SInt 1) -> select (table 1) 255 i .== ite (i .== 0) 0 255
  , testCase "unsigned four bits" $
      assertIsThm $ \(i :: SWord 4) -> select (table 16) 255 i .== sFromIntegral i
  ]
  where table :: Int -> [SWord8]
        table n = take n (map literal [0..])

        signed8 :: Int -> SInt8 -> SBool
        signed8 n i = select (table n) 255 i .== ite (i .< 0) 255 (sFromIntegral i)

-- Lists use the default Mergeable.select. Unreachable entries must never
-- replace an earlier choice or participate in a symbolic merge.
selectWrap :: TestTree
selectWrap = testGroup "selectWrap"
  [ testCase "concrete unsigned" $
      assert $ map unliteral (select rows [0] (0 :: SWord 2)) == [Just 1]
  , testCase "concrete signed" $
      assert $ map unliteral (select rows [0] (0 :: SInt 2)) == [Just 1]
  , testCase "symbolic unsigned" $
      assertIsThm $ \(i :: SWord 2) -> select rows [0] i .== [1 + sFromIntegral i]
  , testCase "symbolic signed" $
      assertIsThm $ \(i :: SInt 2) -> select rows [0] i .== [ite (i .< 0) 0 (1 + sFromIntegral i)]
  , testCase "unreachable row has a different size" $
      assertIsThm $ \(i :: SInt 2) -> select (take 2 rows ++ [[]]) [0] i .== select (take 2 rows) [0] i
  , testCase "short table" $
      assertIsThm $ \(i :: SWord 2) -> select (take 3 rows) [0] i .== [ite (i .== 3) 0 (1 + sFromIntegral i)]
  , testCase "unbounded index" $
      assertIsThm $ \(i :: SInteger) -> select rows [0] i .== [ite (i .< 0 .|| i .>= 5) 0 (1 + i)]
  , testCase "typed and dynamic tables" $
      assertIsThm $ \(i :: SInt 2) ->
        let xs       = concat rows
            typed    = select xs 0 i
            dynamic  = SBV (D.svSelect (map unSBV xs) (unSBV (0 :: SInteger)) (unSBV i))
            expected = ite (i .< 0) 0 (1 + sFromIntegral i)
        in typed .== expected .&& dynamic .== expected
  ]
  where rows :: [[SInteger]]
        rows = [[1], [2], [3], [4], [5]]

mkTest :: IO Bool -> Int -> TestTree
mkTest tst i =
  testCase ("index-" ++ show i)
    (assert tst)

-- prove that the "select" primitive is working correctly
test1 :: Int -> IO Bool
test1 n = isTheorem $ do
            elts <- mkFreeVars n
            err  <- free_
            ind  <- free_
            ind2 <- free_
            let r1 = (select :: [SWord8] -> SWord8 -> SInt8 -> SWord8) elts err ind
                r2 = (select :: [SWord8] -> SWord8 -> SWord8 -> SWord8) elts err ind2
                r3 = slowSearch elts err ind
                r4 = slowSearch elts err ind2
            return $ r1 .== r3 .&& r2 .== r4
 where slowSearch elts err i = ite (i .< 0) err (go elts i)
         where go []     _      = err
               go (x:xs) curInd = ite (curInd .== 0) x (go xs (curInd - 1))

test2 :: Int -> IO Bool
test2 n = isTheorem $ do
            elts1 <- mkFreeVars n
            elts2 <- mkFreeVars n
            let elts = zip elts1 elts2
            err1  <- free_
            err2  <- free_
            let err = (err1, err2)
            ind  <- free_
            ind2 <- free_
            let r1 = (select :: [(SWord8, SWord8)] -> (SWord8, SWord8) -> SInt8 -> (SWord8, SWord8)) elts err ind
                r2 = (select :: [(SWord8, SWord8)] -> (SWord8, SWord8) -> SWord8 -> (SWord8, SWord8)) elts err ind2
                r3 = slowSearch elts err ind
                r4 = slowSearch elts err ind2
            return $ r1 .== r3 .&& r2 .== r4
 where slowSearch elts err i = ite (i .< 0) err (go elts i)
         where go []     _      = err
               go (x:xs) curInd = ite (curInd .== 0) x (go xs (curInd - 1))

test3 :: Int -> IO Bool
test3 n = isTheorem $ do
            eltsI <- mkFreeVars n
            let elts = map Left eltsI
            errI  <- free_
            let err = Left errI
            ind  <- free_
            let r1 = (select :: [Either SWord8 SWord8] -> Either SWord8 SWord8 -> SInt8 -> Either SWord8 SWord8) elts err ind
                r2 = slowSearch elts err ind
            return $ r1 .== r2
 where slowSearch elts err i = ite (i .< 0) err (go elts i)
         where go []     _      = err
               go (x:xs) curInd = ite (curInd .== 0) x (go xs (curInd - 1))
