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

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE EmptyDataDeriving   #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.AllSat(tests) where

import Utils.SBVTestFramework

import Control.Monad(void)
import Data.List (isInfixOf, isSuffixOf, sort, sortOn)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Data.Maybe (fromMaybe)
import Test.Tasty.HUnit (assertEqual)

import qualified Data.SBV.Dynamic as D
import qualified Data.SBV.List as L
import qualified Data.SBV.Maybe as M
import qualified Data.SBV.Tuple as T

data Q deriving (Eq, Ord)
data R
mkSymbolic [''Q, ''R]

data Bundle = EmptyBundle | Bundle Q (Maybe Q)
mkSymbolic [''Bundle]

compoundSorts :: TestTree
compoundSorts = testGroup "compoundSorts"
  [ testCase "Maybe" $ count 2 $ \(_ :: SMaybe Q) -> sTrue
  , testCase "cvc5 optional values" $ do
      r <- allSatWith cvc5{allSatMaxModelCount = Just 6} $ \(_ :: SMaybe Q) (_ :: SMaybe Q) -> sTrue
      complete 5 r
  , testCase "tuple" $ count 2 $ \(_ :: STuple Q Bool) -> sTrue
  , testCase "both signed zeros" $ count 2 $ \(t :: STuple Q Float) -> T.snd t .== 0
  , testCase "nested constructors" $ count 4 $ \(_ :: SBundle) -> sTrue
  , testCase "two optional values" $ count 5 $ \(_ :: SMaybe Q) (_ :: SMaybe Q) -> sTrue
  , testCase "named constant" $ count 3 $ do
      _ <- free "x" :: Symbolic SQ
      registerFunction (sym "y" :: SMaybe Q)
  , testCase "shared partition across tuple and input" $ do
      r <- allSatWith cfg $ do
             _ <- free "p" :: Symbolic (STuple Q Q)
             _ <- free "z" :: Symbolic SQ
             pure sTrue
      let patterns = [(x == y, x == z, y == z) | m <- getModelDictionaries r
                                              , let z = D.cvVal (m Map.! "z")
                                              , D.CV _ (D.CTuple [x, y]) <- [m Map.! "p"]]
      complete 5 r
      assertEqual "equality patterns" [(False,False,False), (False,False,True), (False,True,False), (True,False,False), (True,True,True)] (sort patterns)
  , testCase "list lengths and elements" $ count 4 $ \(xs :: SList Q) -> L.length xs .<= 2
  , testCase "set" $ unsupported $ \(_ :: SSet Q) -> sTrue
  , testCase "array index" $ unsupported $ \(_ :: SArray Q Bool) -> sTrue
  , testCase "array element" $ unsupported $ \(_ :: SArray Bool Q) -> sTrue
  , testCase "absent array" $ count 1 $ \(m :: SMaybe (ArrayModel Q Bool)) -> M.isNothing m
  , testCase "single model needs no blocking clause" $ do
      r <- allSatWith cfg{allSatMaxModelCount = Just 1} $ \(_ :: SArray Bool Q) -> sTrue
      allSatMaxModelCountReached r @? show r
      assertEqual "models" 1 (length (allSatResults r))
  ]
  where cfg = z3{allSatMaxModelCount = Just 6}

        count n p = allSatWith cfg p >>= complete n
        complete n r = do
          not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r) @? show r
          assertEqual "models" n (length (allSatResults r))

        unsupported p = expectSBVError ["allSat", "uninterpreted sort", "array or set"] (allSatWith cfg p)

ignoredFunctions :: TestTree
ignoredFunctions = testGroup "allSatIgnoredFunctions"
  [ testCase "function alone" $ do
      r <- allSatWith cfg $ registerFunction f
      assertEqual "models" 1 (length (allSatResults r))
      "f :: Maybe Q -> Bool" `isInfixOf` show r @? show r
      ("Found one solution.\n" ++ note "f") `isSuffixOf` show r @? show r
  , testCase "uninterpreted field in a user datatype" $ do
      r <- allSatWith cfg $ registerFunction (uninterpret "on bundle" :: SBundle -> SBool)
      note "on bundle" `isSuffixOf` show r @? show r
  , testCase "count both values at a given input" $ do
      r <- allSatWith cfg $ do y <- sBool "y"
                               pure $ y .== f M.sNothing
      assertEqual "f Nothing" [Just False, Just True] (sort (getModelValues "y" r))
      assertEqual "one notice" [note "f"] (filter (isInfixOf "uninterpreted sort") (lines (show r)))
  , testCase "model limit" $ do
      r <- allSatWith cfg{allSatMaxModelCount = Just 1} $ registerFunction f
      ("Search stopped since model count request was reached.\n" ++ note "f") `isSuffixOf` show r @? show r
  , testCase "tracking disabled" $ do
      r <- allSatWith cfg{allSatTrackUFs = False} $ registerFunction f
      "This is the only solution." `isSuffixOf` show r @? show r
  , testCase "ordinary function" $ do
      let g = uninterpret "g" :: SBool -> SBool
      r <- allSatWith cfg $ g sFalse .&& g sTrue
      "This is the only solution." `isSuffixOf` show r @? show r
  ]
  where cfg    = z3{allSatMaxModelCount = Just 5}
        f      = uninterpret "f" :: SMaybe Q -> SBool
        note n = "Differences in " ++ show n ++ " do not count as separate solutions because its type contains an uninterpreted sort."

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

modelNames :: TestTree
modelNames = testGroup "allSatModelNames"
  [ testCase "constant display" $ do
      r <- allSatWith cfg (sym "c'" :: SBool)
      "c' = True" `isInfixOf` show r @? show r
  , testCase "constant lookup" $ do
      r <- allSatWith cfg $ registerFunction (sym "a constant" :: SBool)
      assertEqual "constant values" [Just False, Just True] (sort (getModelValues "a constant" r))
  , testCase "constant and function" $ do
      let f = uninterpret "f'" :: SBool -> SBool
      r <- allSatWith cfg $ f (sym "c'" :: SBool)
      assertEqual "constant values" [Just False, Just False, Just True, Just True] (sort (getModelValues "c'" r))
      all (Map.member "f'" . getModelUIFuns) (allSatResults r) @? show r
      not ("|f'|" `isInfixOf` show r || "|c'|" `isInfixOf` show r) @? show r
  , testCase "ignore constant by its original name" $ do
      r <- allSatWith cfg{isNonModelVar = (== "c'")} $ registerFunction (sym "c'" :: SBool)
      assertEqual "no visible variables" [Map.empty] (getModelDictionaries r)
  , testCase "ignore function by its original name" $ do
      r <- allSatWith cfg{isNonModelVar = (== "f'")} $ registerFunction (uninterpret "f'" :: SBool -> SBool)
      assertEqual "one model" 1 (length (allSatResults r))
      all (Map.null . getModelUIFuns) (allSatResults r) @? show r
  , testCase "observable keeps literal bars" $ do
      r <- allSatWith cfg $ observe "|label|" (sym "plain" :: SBool)
      assertEqual "observable" [Just True] (getModelValues "|label|" r)
  ]
  where cfg = z3{allSatMaxModelCount = Just 5}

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

-- Block a function and an ordinary input together. Either one can
-- change independently, so rejecting a model must use a disjunction.
mixedBlocking :: TestTree
mixedBlocking = goldenString "allSatMixedBlocking" $ do
  let f = uninterpret "flag" :: SBool -> SBool
  r <- allSatWith z3{allSatMaxModelCount = Just 5} $ do
    _ <- sBool "x"
    pure $ f sFalse
  not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r) @? show r
  assertEqual "solutions" 4 (length (allSatResults r))
  let pairs = [(x, fromCV @Bool $ fromMaybe def (lookup [True] [(map fromCV args, v) | (args, v) <- rows]))
              | m <- allSatResults r, Just x <- [getModelValue "x" m :: Maybe Bool]
              , Just (_, _, Right (rows, def)) <- [getModelUIFunValue "flag" m]]
  pure $ unlines (map show (sort pairs))

nonTable :: TestTree
nonTable = testGroup "allSat non-table"
  [ goldenString "allSatIdentity" $ do
      r <- allSatWith cfg $ do
        let f = uninterpret "f" :: SWord 2 -> SWord 2
        constrain $ quantifiedBool $ \(Forall x) -> f x .== x
        x <- free "x"
        pure $ f x .== x
      complete 4 r
      pure $ show (sort (getModelValues "x" r :: [Maybe (WordN 2)])) ++ "\n"
  , testCase "quoted function" $ do
      let f = uninterpret "next value" :: SWord 16 -> SWord 16
      r <- allSatWith cfg $ quantifiedBool $ \(Forall x) -> f x .== x + 1
      complete 1 r
  , testCase "integer projection" $ do
      let f = uninterpret "f" :: SInteger -> SInteger -> SInteger
      r <- allSatWith cfg $ quantifiedBool $ \(Forall x) (Forall y) -> f x y .== x
      complete 1 r
  , testCase "two possible bodies" $ do
      let f = uninterpret "branch" :: SWord 3 -> SWord 3
      r <- allSatWith cfg $ quantifiedBool (\(Forall x) -> f x .== x)
                        .|| quantifiedBool (\(Forall y) -> f y .== y + 1)
      complete 2 r
  , testCase "reject a model-local reference" $ do
      -- Simulate a function value that mentions a solver helper. Reusing
      -- this as-is could silently change the previous model's meaning.
      let change cmd | Text.pack "(get-value (f)" `Text.isPrefixOf` cmd
                     = Text.pack "(echo \"((f (lambda ((x Int)) (+ x helper!0))))\")"
                     | True = cmd
          f = uninterpret "f" :: SInteger -> SInteger
      expectSBVError ["Cannot block", "closed SMT-LIB lambda"] $
        allSatWith cfg{smtLib2Compliant = False, solver = (solver cfg){preprocess = change}} (f 0 .== 1)
  ]
  where cfg = z3{allSatMaxModelCount = Just 5}
        complete n r = do
          not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r) @? show r
          assertEqual "solutions" n (length (allSatResults r))

tests :: TestTree
tests =
  testGroup "Basics.AllSat"
    [ sortPartitions
    , compoundSorts
    , ignoredFunctions
    , modelNames
    , functionNames
    , functionLogic
    , mixedBlocking
    , nonTable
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
    , goldenCapturedIO   "allSat8" $ \rf -> do
          r <- allSatWith z3{verbose=True, redirectVerbose=Just rf, allSatMaxModelCount=Just 2} t5
          assertEqual "unique successor function" 1 (length (allSatResults r))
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
