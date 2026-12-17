-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.AllSat
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test suite for basic allsat calls
-----------------------------------------------------------------------------

{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.AllSat(tests) where

import Utils.SBVTestFramework

import Control.Monad(void)
import Data.List (isSuffixOf, sortOn)

import qualified Control.Exception as C

data Q
mkSymbolic [''Q]

tests :: TestTree
tests =
  testGroup "Basics.AllSat"
    [ testCase "unknown before the first solution" $ do
        -- Exercise both enumeration algorithms without relying on a timeout.
        let cfg = z3{solverSetOptions = [], satCmd = "(echo \"unknown\")"}
            check r = do allSatSolverReturnedUnknown r @? show r
                         null (allSatResults r) @? show r
                         showsAs r "Search stopped because the solver returned unknown."
        check =<< allSatWith cfg (\(x :: SBool) -> x)
        check =<< allSatWith cfg t3
    , testCase "other searches with no models" $ do
        let empty = AllSatResult False False False []
        showsAs empty "No solutions found."
        showsAs (empty {allSatSolverReturnedDSat = True}) "Search stopped since the result was delta-satisfiable."
        showsAs (empty {allSatMaxModelCountReached = True}) "Search stopped since model count request was reached."
    , testCase "unknown after one solution does not imply uniqueness" $ do
        one <- allSat $ \(x :: SBool) -> x
        let partial = one {allSatSolverReturnedUnknown = True}
        "This is the only solution." `isSuffixOf` show one @? show one
        "Found one solution. Search stopped because the solver returned unknown." `isSuffixOf` show partial @? show partial
    , goldenVsStringShow "allSat1" t1
    , goldenVsStringShow "allSat2" t2
    , goldenVsStringShow "allSat3" $            allSat $ \x -> x .== (0::SFloat)
    , goldenVsStringShow "allSat4" $            allSat $ \x -> x .<  (0::SWord8)
    , goldenVsStringShow "allSat5" $ fmap srt $ allSat $ \x y -> x .< y .&& y .< (4::SWord8)
    , goldenVsStringShow "allSat6" $            allSat t3
    , goldenCapturedIO   "allSat7" $ \rf -> void (allSatWith z3{verbose=True, redirectVerbose=Just rf} t4)
    , goldenCapturedIO   "allSat8" $ \rf -> void (allSatWith z3{verbose=True, redirectVerbose=Just rf} t5)
                                            `C.catch` (\(e :: C.SomeException) -> appendFile rf ("\nEXCEPTION CAUGHT:\n" ++ show e ++ "\n"))
    ]

srt :: AllSatResult -> AllSatResult
srt r@AllSatResult{allSatResults = ms} = r { allSatResults = sortOn (show . SatResult) ms }

t1 :: IO AllSatResult
t1 = allSat $ do x <- free "x"
                 y <- free "y"
                 return $ x .== (y :: SQ)

t2 :: IO AllSatResult
t2 = allSat $ do x <- free "x"
                 y <- free "y"
                 z <- free "z"
                 return $ x .== (y :: SQ) .&& z .== (z :: SQ)

t3 :: ConstraintSet
t3 = do x <- free "x"
        y <- free "y"
        constrain $ \(Forall z) -> x .< (y::SWord8) .&& y .< 3 .&& z .== (z::SWord8)

t4 :: ConstraintSet
t4 = do x <- sInteger "x"
        y <- sInteger "y"
        z <- sInteger "z"

        let range = (1, 15)

        constrain $ x `inRange` range
        constrain $ y `inRange` range
        constrain $ z `inRange` range

        constrain $ distinct [x, y, z]

t5 :: ConstraintSet
t5 = constrain $ \(Forall x) -> uninterpret "f" x .== x+(1::SInteger)
