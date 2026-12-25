-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.CaseCapture
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Pattern variables deliberately shadow names in the scrutinee.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE QuasiQuotes         #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-name-shadowing #-}

module TestSuite.Basics.CaseCapture (tests) where

import Utils.SBVTestFramework
import Test.Tasty.HUnit (assertEqual)
import qualified Data.SBV.List as L
import Data.SBV.Maybe (sJust, sNothing)
import Data.SBV.TP
import Data.SBV.Tuple (tuple)

tests :: TestTree
tests = testGroup "Basics.CaseCapture"
  [ testCase "nested field uses the outer argument" $
      assertEqual "f 1 is (101, Just 2)" (Just 103) (unliteral (nestedField 1))
  , testCase "direct tuple components use the outer argument" $
      assertEqual "101 + 2" (Just 103) (unliteral (directTuple 1))
  , testCase "symbolic tuple projections" $
      assertIsThm $ \a -> nestedField a .== 100 + 3 * a .&& directTuple a .== 100 + 3 * a
  , testCase "list tail shadows the input" $
      assertEqual "second element plus length of rest" (Just 4) (unliteral (second (literal [1,2,3,4])))
  , testCase "variable in guard and result" $
      assertEqual "increment before matching" [Just 0, Just 6] (map (unliteral . guarded) [4,5])
  , testCase "as-pattern shadows the input" $
      assertEqual "Just value" (Just (Just 7)) (unliteral (whole (sJust 7)))
  , testCase "nested case shadows the outer pattern" $
      assertEqual "increment the field" (Just 8) (unliteral (inner (sJust 7)))
  , goldenString "sCaseCapture" $ pure $ unlines
      [ "nestedField 1     = " ++ show (nestedField 1)
      , "directTuple 1     = " ++ show (directTuple 1)
      , "second [1,2,3,4]  = " ++ show (second (literal [1,2,3,4]))
      , "second [1]        = " ++ show (second (literal [1]))
      , "guarded 4         = " ++ show (guarded 4)
      , "guarded 5         = " ++ show (guarded 5)
      , "whole (Just 7)    = " ++ show (whole (sJust 7))
      , "whole Nothing     = " ++ show (whole sNothing)
      , "inner (Just 7)    = " ++ show (inner (sJust 7))
      , "inner Nothing     = " ++ show (inner sNothing)
      ]
  , goldenCapturedIO "pCaseCapture" $ \file -> do
      proof <- runTPWith z3{redirectVerbose = Just file} $
        calc "rebuild" (\(Forall @"xs" (xs :: SList Integer)) -> L.null xs .|| (L.head xs .: L.tail xs) .== xs) $
          \xs -> let original = xs in []
              |- [pCase| xs of
                   []     -> trivial
                   x : xs -> case xs of
                               []     -> (x .: L.nil) .== original =: sTrue =: qed
                               y : xs -> (x .: y .: xs) .== original =: sTrue =: qed |]
      appendFile file (show proof ++ "\n")
  ]
  where f :: SInteger -> STuple Integer (Maybe Integer)
        f a = tuple (a + 100, sJust (a * 2))

        nestedField :: SInteger -> SInteger
        nestedField a = [sCase| f a of (a, Just y) -> a + y; _ -> 0 |]

        directTuple :: SInteger -> SInteger
        directTuple a = [sCase| tuple (a + 100, sJust (a * 2)) of (a, Just y) -> a + y; _ -> 0 |]

        second :: SList Integer -> SInteger
        second xs = [sCase| xs of _ : y : xs -> y + L.length xs; _ -> 0 |]

        guarded :: SInteger -> SInteger
        guarded x = [sCase| x + 1 of x | x .> 5 -> x; _ -> 0 |]

        whole :: SMaybe Integer -> SMaybe Integer
        whole m = [sCase| m of m@(Just _) -> m; Nothing -> sNothing |]

        inner :: SMaybe Integer -> SInteger
        inner m = [sCase| m of
                       Just x  -> case x + 1 of { x -> x }
                       Nothing -> 0 |]
