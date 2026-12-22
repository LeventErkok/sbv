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
import Data.List (isSuffixOf, sort, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Test.Tasty.HUnit (assertEqual)

import qualified Control.Exception as C

data Q
data R
mkSymbolic [''Q, ''R]

-- Compare equality patterns within each model. Names chosen by the solver
-- for elements of an uninterpreted sort have no meaning across models.
sortPartitions :: TestTree
sortPartitions = testGroup "sortPartitions"
  [ testCase "distinct first" $ do
      r <- allSatWith cfg $ do
             x <- free "x"
             y <- free "y"
             softConstrain $ x ./= (y :: SQ)
             pure sTrue
      check [("x", "y")] [[False], [True]] r
  , testCase "three variables" $ do
      r <- allSatWith cfg $ do
             _ <- symbolics ["x", "y", "z"] :: Symbolic [SQ]
             pure sTrue
      check [("x", "y"), ("x", "z"), ("y", "z")]
            [[True, True, True], [True, False, False], [False, True, False], [False, False, True], [False, False, False]] r
  , testCase "independent sorts" $ do
      r <- allSatWith cfg $ do
             _ <- symbolics ["x", "y"] :: Symbolic [SQ]
             _ <- symbolics ["a", "b"] :: Symbolic [SR]
             pure sTrue
      check [("x", "y"), ("a", "b")] [[p, q] | p <- [False, True], q <- [False, True]] r
  , testCase "interpreted value and uninterpreted sort" $ do
      r <- allSatWith cfg $ do
             x <- free "x"
             y <- free "y"
             softConstrain $ x ./= (y :: SQ)
             _ <- sBool "b"
             sBool "t"
      check [("x", "y"), ("b", "t")] [[p, q] | p <- [False, True], q <- [False, True]] r
  , testCase "free variable and named constant" $ do
      r <- allSatWith cfg $ do
             x <- free "x"
             softConstrain $ x ./= (sym "y" :: SQ)
             pure sTrue
      check [("x", "y")] [[False], [True]] r
  , testCase "ignored variables do not split a partition" $ do
      r <- allSatWith cfg{isNonModelVar = (== "z")} $ do
             _ <- symbolics ["x", "y", "z"] :: Symbolic [SQ]
             pure sTrue
      check [("x", "y")] [[False], [True]] r
  ]
  where cfg = z3{allSatMaxModelCount = Just 6}

        check pairs expected r = do
          let actual = [[m Map.! x == m Map.! y | (x, y) <- pairs] | m <- getModelDictionaries r]
          not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r) @? show r
          assertEqual "equality patterns" (sort expected) (sort actual)

-- Each unary Boolean function is fixed at False and free at True, so
-- there must be two choices per function, irrespective of its name.
functionNames :: TestTree
functionNames = testGroup "allSatFunctionNames"
  [ testCase "apostrophe"          $ check ["f'"] []
  , testCase "long quoted name"    $ check ["a function name with spaces longer than the generated identifier"] []
  , testCase "model function"      $ check ["f", "f_model1"] []
  , testCase "function rejector"   $ check ["f"] ["f_model1_reject"]
  , testCase "combined rejector"   $ check ["f"] ["uiFunRejector_model_1"]
  , testCase "quantified argument" $ check ["x!0"] []
  ]
  where check :: [String] -> [String] -> IO ()
        check names constants = do
          let expected = 2 ^ length names
              problem :: ConstraintSet
              problem = do setLogic Logic_ALL
                           mapM_ (\n -> constrain $ (uninterpret n :: SBool -> SBool) sFalse) names
                           mapM_ (\n -> constrain (sym n :: SBool)) constants
          r <- allSatWith z3{allSatMaxModelCount = Just (expected + 1)} problem
          not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r) @? show r
          assertEqual "function interpretations" expected (length (allSatResults r))

-- For either value of x, f x is fixed and f (not x) is free.
functionLogic :: TestTree
functionLogic = testGroup "allSatFunctionLogic"
  [ testCase "automatic logic" $ check z3 Nothing
  , testCase "explicit QF_UFBV" $ check z3 (Just QF_UFBV)
  , testCase "cvc5 automatic logic" $ check cvc5 Nothing
  , testCase "explicit ALL" $ check z3 (Just Logic_ALL)
  , testCase "tracking disabled" $ check z3{allSatTrackUFs = False} Nothing
  , testCase "binary function" $ do
      r <- allSatWith z3{allSatMaxModelCount = Just 17} $ registerFunction (uninterpret "g" :: SBool -> SBool -> SBool)
      complete r
      assertEqual "all binary Boolean functions" 16 (length (allSatResults r))
  , testCase "two functions" $ do
      let problem :: ConstraintSet
          problem = do registerFunction (uninterpret "f'" :: SBool -> SBool)
                       registerFunction (uninterpret "g"  :: SBool -> SBool)
      r <- allSatWith z3{allSatMaxModelCount = Just 17} problem
      complete r
      assertEqual "all pairs of unary Boolean functions" 16 (length (allSatResults r))
  ]
  where check :: SMTConfig -> Maybe Logic -> IO ()
        check cfg logic = do
          r <- allSatWith cfg{allSatMaxModelCount = Just 5} $ do
                 mapM_ setLogic logic
                 x <- sBool "x"
                 pure $ (uninterpret "f" x :: SBool) .== sNot x
          complete r
          if allSatTrackUFs cfg
             then do let expected = [(x, a, b) | x <- bools, a <- bools, b <- bools, (if x then b else a) /= x]
                     assertEqual "x, f False, f True" expected (sort (map values (allSatResults r)))
             else assertEqual "only x" [Just False, Just True] (sort (getModelValues "x" r))

        bools = [False, True]

        values :: SMTResult -> (Bool, Bool, Bool)
        values m
          | Just x <- getModelValue "x" m
          , Just (_, _, Right (rows, def)) <- getModelUIFunValue "f" m
          = let at a = fromCV $ fromMaybe def (lookup [a] [(map fromCV args, v) | (args, v) <- rows])
            in (x, at False, at True)
          | True = error "Expected a Boolean input and a function table"

        complete r = not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r) @? show r

tests :: TestTree
tests =
  testGroup "Basics.AllSat"
    [ sortPartitions
    , functionNames
    , functionLogic
    , testCase "unknown before the first solution" $ do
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
