-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Optimization.Query
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Interactive optimization and isolation of successive searches.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Optimization.Query (tests) where

import Control.Exception (SomeException, displayException, try)
import Control.Monad (forM_, void)
import Data.List (isInfixOf, nub, permutations, sort)
import Test.Tasty.HUnit (assertBool, assertEqual)

import Data.SBV.Control
import qualified Data.SBV.Trans.Control as T
import Utils.SBVTestFramework

tests :: TestTree
tests = testGroup "Optimization.Query"
  [ testCase "switch priorities" switching
  , testCase "restart Pareto" restart
  , testCase "nested frames" frames
  , testCase "reset restores objectives" resetGoals
  , testCase "symbolic table survives pop and reset" tables
  , testCase "independent observables" observables
  , testCase "independent soft groups" softGroups
  , testCase "extension fields" extensions
  , testCase "getSMTResult recognizes extension fields" queryExtension
  , testCase "caseSplit recognizes extension fields" splitExtension
  , testCase "independent mixed bounds in query" $ mixedBounds $ \goals ->
      runSMT $ goals >> query (getOptimizeResult Independent)
  , testCase "independent mixed bounds in optimize" $ mixedBounds (optimize Independent)
  , testCase "interrupted Pareto" interrupted
  , testCase "missing objectives" $ expectError "no objectives" $
      runSMT $ query $ getOptimizeResult Lexicographic
  , testCase "validation" $ expectError "optimizeValidateConstraints" $
      runSMTWith z3{optimizeValidateConstraints = True} $ problem >> query (getOptimizeResult Independent)
  , testCase "model requires new check" $ forM_ (Pareto (Just 0) : styles) $ \style ->
      expectError "checkSat" $ runSMT $ do
        (x, _) <- problem
        query $ getOptimizeResult style >> getValue x
  ]

problem :: Symbolic (SInteger, SInteger)
problem = do
  x <- sInteger "x"
  y <- sInteger "y"
  constrain $ x .>= 0 .&& y .>= 0 .&& x + y .== 10
  maximize "first" x
  maximize "second" y
  pure (x, y)

point :: SMTResult -> (Integer, Integer)
point r@Satisfiable{}
  | Just x <- getModelValue "x" r, Just y <- getModelValue "y" r = (x, y)
point r = error $ "Missing optimal model in " ++ show (SatResult r)

styles :: [OptimizeStyle]
styles = [Lexicographic, Independent, Pareto Nothing]

-- Compare both APIs against the known answers. Z3 may return the fronts in any order.
checkResult :: OptimizeStyle -> OptimizeResult -> IO ()
checkResult Lexicographic (LexicographicResult m) =
  assertEqual "first goal has priority" (10, 0) (point m)
checkResult Independent (IndependentResult ms) =
  assertEqual "one model per goal" [("first", (10, 0)), ("second", (0, 10))] (map (fmap point) ms)
checkResult (Pareto Nothing) (ParetoResult (False, ms)) =
  assertEqual "all fronts" [(x, 10-x) | x <- [0..10]] (sort (map point ms))
checkResult style r = assertFailure $ show style ++ " returned " ++ show r

switching :: IO ()
switching = do
  forM_ styles $ \style -> optimizeWith z3 style (void problem) >>= checkResult style
  forM_ (permutations styles) $ \order -> runSMT $ do
    (x,y) <- problem
    query $ do
      let ordinary = do ensureSat
                        xy <- (,) <$> getValue x <*> getValue y
                        io $ assertEqual "ordinary check is lexicographic" (10, 0) xy
      ordinary
      forM_ order $ \style -> getOptimizeResult style >>= io . checkResult style
      forM_ order $ \style -> do
        getOptimizeResult style >>= io . checkResult style
        ordinary

restart :: IO ()
restart = runSMT $ do
  _ <- problem
  query $ do
    forM_ [0, 3, 3] $ \n -> do
      r <- getOptimizeResult (Pareto (Just n))
      case r of
        ParetoResult (True, ms) -> io $ do
          let ps = map point ms
          assertEqual "limit" n (length ps)
          assertEqual "distinct" ps (nub ps)
          assertBool "valid fronts" $ all (\(x,y) -> x >= 0 && y >= 0 && x+y == 10) ps
        _ -> io $ assertFailure (show r)
    T.getOptimizeResult (Pareto Nothing) >>= io . checkResult (Pareto Nothing)

frames :: IO ()
frames = runSMT $ do
  (x,_) <- problem
  query $ do
    push 1
    constrain $ x .<= 4
    r <- getOptimizeResult Lexicographic
    case r of
      LexicographicResult m -> io $ assertEqual "local optimum" (4, 6) (point m)
      _ -> io $ assertFailure (show r)
    getAssertionStackDepth >>= io . assertEqual "parent frame" 1
    constrain $ x .> 4
    forM_ styles $ \style -> do
      u <- getOptimizeResult style
      case (style, u) of
        (Lexicographic, LexicographicResult Unsatisfiable{})                            -> pure ()
        (Independent,   IndependentResult [(_, Unsatisfiable{}), (_, Unsatisfiable{})]) -> pure ()
        (Pareto{},      ParetoResult (False, []))                                       -> pure ()
        _ -> io $ assertFailure (show u)
    pop 1
    getOptimizeResult Independent >>= io . checkResult Independent
    getAssertionStackDepth >>= io . assertEqual "back at root" 0

resetGoals :: IO ()
resetGoals = runSMT $ do
  (x,y) <- problem
  query $ do
    push 1
    constrain $ x .== 2
    ensureSat
    resetAssertions
    constrain $ x .>= 0 .&& y .>= 0 .&& x + y .== 7
    ensureSat
    xy <- (,) <$> getValue x <*> getValue y
    io $ assertEqual "only the new constraints apply" (7, 0) xy
    r <- getOptimizeResult Independent
    case r of
      IndependentResult ms -> io $ assertEqual "both objectives restored" [(7, 0), (0, 7)] (map (point . snd) ms)
      _ -> io $ assertFailure (show r)

tables :: IO ()
tables = runSMT $ do
  (x, y) <- problem
  let t = select [x, y] 0 x
  constrain $ t .== 9
  query $ do
    _ <- getOptimizeResult Independent
    ensureSat
    getValue x >>= io . assertEqual "table selects y" 1
    resetAssertions
    constrain $ x .== 1 .&& y .== 4
    ensureSat
    getValue t >>= io . assertEqual "restored table entries" 4

observables :: IO ()
observables = do
  r <- runSMT $ do
    x <- sInteger "x"
    constrain $ x .>= 0 .&& x .<= 10
    maximize "large" (observe "seen" x)
    minimize "small" x
    query $ getOptimizeResult Independent
  case r of
    IndependentResult ms -> assertEqual "observed x in each model" [Just 10, Just (0 :: Integer)]
                                        [getModelValue "seen" m | (_, m) <- ms]
    _ -> assertFailure (show r)

-- The unnamed group precedes the first named objective until reset.
-- The two members of group A always share one independent model.
softGroups :: IO ()
softGroups = do
  let goals = do x <- sInteger "x"
                 constrain $ x .>= 0 .&& x .<= 10
                 softConstrain $ x .== 0
                 maximize "highest" x
                 assertWithPenalty "two"   (x .== 2) (Penalty 3 (Just "A"))
                 assertWithPenalty "zero"  (x .== 0) DefaultPenalty
                 assertWithPenalty "three" (x .== 3) (Penalty 1 (Just "A"))
                 pure x
      check (IndependentResult ms) =
        assertEqual "optimum of each group" [("highest", Just 10), ("two", Just 2), ("zero", Just 0), ("three", Just 2)]
                    [(n, getModelValue "x" m :: Maybe Integer) | (n, m) <- ms]
      check r = assertFailure (show r)
  optimize Independent (void goals) >>= check
  runSMT $ do
    x <- goals
    query $ do
      getOptimizeResult Independent >>= io . check
      resetAssertions
      constrain $ x .>= 0 .&& x .<= 10
      getOptimizeResult Independent >>= io . check

extensions :: IO ()
extensions = forM_ [unbounded, strict] $ \goals ->
  forM_ [Lexicographic, Independent, Pareto (Just 1)] $ \style -> do
    r <- runSMT $ goals >> query (getOptimizeResult style)
    let check m = assertBool "objective value" $ not (null (getModelObjectives m))
    case r of
      LexicographicResult m@SatExtField{}      -> check m
      IndependentResult [(_, m@SatExtField{})] -> check m
      ParetoResult (True, [m@SatExtField{}])   -> check m
      _ -> assertFailure (show r)
 where unbounded = sInteger "x" >>= maximize "goal"
       strict = do x <- sReal "x"
                   constrain $ x .< 1
                   maximize "goal" x

-- A feasible witness for x is not an optimum when the bound is strict
-- or missing. Once the bound is attained the ordinary model must work again.
queryExtension :: IO ()
queryExtension = runSMT $ do
  x <- sReal "x"
  maximize "limit" x
  query $ do
    getSMTResult >>= io . checkExtension "oo"
    constrain $ x .< 1
    T.getSMTResult >>= io . checkExtension "epsilon"
    constrain $ x .<= 0
    r <- getSMTResult
    io $ case (r, getModelObjectiveValue "limit" r) of
      (Satisfiable{}, Just (RegularCV v)) -> do
        assertEqual "attained objective" (0 :: AlgReal) (fromCV v)
        assertEqual "ordinary model" (Just (0 :: AlgReal)) (getModelValue "x" r)
      _ -> assertFailure (show (SatResult r))
    getValue x >>= io . assertEqual "current model" 0

splitExtension :: IO ()
splitExtension = runSMT $ do
  x <- sReal "x"
  maximize "limit" x
  query $ do
    r <- caseSplit False [("strict", x .< 1)]
    case r of
      Just ("strict", m) -> io $ checkExtension "epsilon" m
      _ -> io $ assertFailure "Expected a model for the strict case"

checkExtension :: String -> SMTResult -> IO ()
checkExtension expected m = case (m, getModelObjectiveValue "limit" m) of
  (SatExtField{}, Just v@ExtendedCV{}) -> do
    assertBool (show v) $ expected `isInfixOf` show v
    assertEqual "no concrete optimum" (Nothing :: Maybe AlgReal) (getModelValue "x" m)
  _ -> assertFailure $ "Expected " ++ expected ++ " in " ++ show (SatResult m)

-- A soft group occupies a model index but has no numeric objective value.
-- Check both orders so filtering out soft groups cannot shift the indices.
mixedBounds :: (ConstraintSet -> IO OptimizeResult) -> IO ()
mixedBounds runOpt = forM_ [False, True] $ \strict -> do
  r <- runOpt $ do
    x <- sReal "x"
    y <- sInteger "y"
    constrain $ y .<= 10
    let limit = maximize "limit" x
        soft  = assertWithPenalty "prefer" (y .== 3) DefaultPenalty
        cap   = maximize "cap" y
    if strict then constrain (x .< 1) >> cap >> soft >> limit
              else limit >> soft >> cap
  case r of
    IndependentResult ms
      | Just unachieved <- lookup "limit" ms
      , Just capped@Satisfiable{} <- lookup "cap" ms
      , Just preferred@Satisfiable{} <- lookup "prefer" ms
      , Just (RegularCV v) <- getModelObjectiveValue "cap" capped -> do
          checkExtension (if strict then "epsilon" else "oo") unachieved
          assertEqual "finite objective" (10 :: Integer) (fromCV v)
          assertEqual "finite model" (Just (10 :: Integer)) (getModelValue "y" capped)
          assertEqual "soft model" (Just (3 :: Integer)) (getModelValue "y" preferred)
          assertEqual "one objective per numeric model" [1, 1, 0]
                      (map (length . getModelObjectives) [unachieved, capped, preferred])
    _ -> assertFailure (show r)

-- Echo a deterministic solver reply without relying on a timeout. Z3's
-- SMT-LIB compliance option would keep the quotes around the reply.
interrupted :: IO ()
interrupted = do
  let cfg = z3{solverSetOptions = [], satCmd = "(echo \"unknown\")"}
  r <- optimizeWith cfg (Pareto Nothing) (void problem)
  q <- runSMTWith cfg $ problem >> query (getOptimizeResult (Pareto Nothing))
  assertEqual "interactive interruption" (show r) (show q)
  case r of
    ParetoResult (False, [u@Unknown{}]) -> do
      assertBool "no first front" $ "Pareto enumeration incomplete" `isInfixOf` show r
      LexicographicResult m <- optimize Lexicographic (void problem)
      let msg = show (ParetoResult (False, [m, u]))
      assertBool msg $ all (`isInfixOf` msg) ["Pareto front #1", "Pareto enumeration incomplete", "Unknown"]
                    && not (any (`isInfixOf` msg) ["front #2", "requested by the user", "Unique"])
    _ -> assertFailure (show r)

expectError :: String -> IO a -> IO ()
expectError what action = do
  res <- try (void action) :: IO (Either SomeException ())
  case res of
    Left e   -> assertBool (displayException e) $ what `isInfixOf` displayException e
    Right () -> assertFailure $ "Expected error containing " ++ show what
