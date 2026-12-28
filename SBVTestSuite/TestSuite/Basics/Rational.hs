-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Rational
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Soundness of rationals. Rationals used to be pairs of integers for the solver, not
-- kept in lowest terms, which led to wrong answers: Equal rationals were not interchangeable,
-- and the constructor did not handle negative or zero denominators. Each test notes what the
-- right answer is.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Rational(tests) where

import Utils.SBVTestFramework

import Data.SBV.Control
import Data.SBV.Tuple (tuple)
import Data.SBV.TP    (runTPWith, tpQuiet, lemma)
import qualified Data.SBV.List as L
import qualified Data.SBV.Maybe as M

import Control.Exception (try, SomeException)
import Control.Monad (forM_, when)
import Data.List (isInfixOf, sort)
import qualified Data.Map.Strict as Map
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Random (mkStdGen, randomRs)
import Test.Tasty.HUnit (assertBool, assertEqual)

-- | Run the action, record the result or the exception.
record :: Show a => TestName -> IO a -> TestTree
record nm act = goldenString nm $ do
   res <- try act
   pure $ case res of
            Left (e :: SomeException) -> "EXCEPTION:\n" ++ show e ++ "\n"
            Right r                   -> "RESULT: "     ++ show r ++ "\n"

-- | Real to rational and back
rt :: SReal -> SReal
rt = sRationalToSReal . sRealToSRational

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Rational"
   [ -- Equal rationals must be interchangeable: In a list, in a tuple, as an argument to a function, as an index. All theorems.
     record "rational_congruenceList"  $ prove $ \(p :: SRational) q -> p .== q .=> L.singleton p .== L.singleton q
   , record "rational_congruenceTuple" $ prove $ \(p :: SRational) q -> p .== q .=> tuple (p, 0 :: SInteger) .== tuple (q, 0)
   , record "rational_congruenceFun"   $ prove $ \(p :: SRational) q -> let f :: SRational -> SInteger
                                                                            f = uninterpret "f"
                                                                        in p .== q .=> f p .== f q
   , testCase "rational_congruenceArray" $ expectIndexRejection "Rational" $ prove $ \(p :: SRational) q (a :: SArray Rational Integer) -> p .== q .=> readArray a p .== readArray a q

     -- The value of 1 % (-1) is -1, so the first one is not a theorem, and the second one is.
   , record "rational_negativeDenominator1" $ prove $ \(d :: SInteger) -> d .== -1 .=> (1 .% d) .>= 0
   , record "rational_negativeDenominator2" $ prove $ \(d :: SInteger) -> d .== -1 .=> (1 .% d) .== (-1) .% 1

     -- No value is equal to both 1 and 2, whatever the denominator is: Unsatisfiable.
   , record "rational_zeroDenominator"      $ sat   $ \(d :: SInteger) -> (0 .% d) .== 1 .&& (0 .% d) .== 2

     -- A zero denominator that we can see is an error, as in Haskell
   , record "rational_zeroDenominatorConstant" $ prove $ \(n :: SInteger) -> (n .% 0) .== (n .% 0)

     -- Likewise for division: The result of dividing by zero is unspecified, but it is a single value.
   , record "rational_divisionByZero1"        $ sat   $ \(p :: SRational) (q :: SRational) -> q .== 0 .&& p / q .== 1 .&& p / q .== 2
   , record "rational_divisionByZero2"        $ prove $ \(p :: SRational) (q :: SRational) -> q .== 0 .=> p / q .== 0
   , record "rational_divisionByZeroConstant" $ prove $ \(p :: SRational) -> p / 0 .== p / 0
   , record "rational_division"               $ prove $ \(p :: SRational) (q :: SRational) -> q ./= 0 .=> (p / q) * q .== p

     -- Converting a real to a rational must not assume that the real is rational. So, the following is not a theorem:
     -- The second conjunct says x is rational, and that is not the case if b is false. The solver cannot decide this,
     -- so we put a time limit: The point is that it is not proven.
   , record "rational_conversionAssumes" $ prove $ do
                 setTimeOut 2000
                 x <- sReal "x"
                 b <- sBool "b"
                 let v = ite b (rt x) x
                 pure $ v .== x .&& quantifiedBool (\(Exists (q :: SRational)) -> sRationalToSReal q .== x)

     -- Going from a rational to a real and back is the identity: Theorem.
   , record "rational_roundTrip" $ prove $ \(q :: SRational) -> sRealToSRational (sRationalToSReal q) .== q

     -- Same, in TP. Note that the conversion is under a quantifier here, which used to be rejected with an internal error.
   , record "rational_roundTripTP" $ fmap (takeWhile (/= ' ') . show) $ runTPWith (tpQuiet True defaultSMTCfg) $
        lemma "roundTrip" (\(Forall @"q" q) -> sRealToSRational (sRationalToSReal q) .== q) []

     -- The conversion is a function: Theorem.
   , record "rational_conversionFunction" $ prove $ \(x :: SReal) y -> x .== y .=> sRealToSRational x .== sRealToSRational y
   , testGroup "linear rationals"
       [ testCase "interval"     $ witness (\x -> x .> 1/35 .&& x .< 1/34) (\v -> v > 1/35 && v < 1/34)
       , testCase "rounding"     $ witness (\x -> sRationalToSIntegerRoundToEven x .== 3 .&& x .> 10/3)
                                           (\v -> round v == (3 :: Integer) && v > 10/3)
       , testCase "cvc5 scaling" cvc5Scaling
       , testCase "literal division" literalDivision
       , testCase "eligibility"  linearEligibility
       , testCase "generated equations" linearEquations
       , testCase "sessions"     linearSessions
       ]
   , testGroup "rational roots"
       [ testCase "fresh"        $ noRoot (sRational "x")
       , testCase "empty list"   $ noRoot (pure (literal [] `L.elemAt` 0))
       , testCase "from Nothing" $ noRoot (pure (M.fromJust M.sNothing))
       , testCase "incremental"  $ do
           result <- runSMT $ do
             setTimeOut 5000
             x <- sRational "x"
             constrain $ x .< 2  -- Reuse the initial constant in a later batch.
             query $ do ensureSat
                        push 1
                        constrain $ x*x .== 2
                        r <- checkSat
                        pop 1
                        constrain $ x .== 1.5
                        ensureSat
                        v <- getValue x
                        pure (r,v)
           assertEqual "only the nonlinear frame is inconsistent" (Unsat, 1.5) result
       , testCase "recognition" recognition
       , testCase "generated polynomials" polynomialRoots
       ]
   ]

noRoot :: Symbolic SRational -> IO ()
noRoot term = do
  result <- runSMT $ do
    setTimeOut 5000
    x <- term
    constrain $ x*x .== 2
    query checkSat
  assertEqual "a rational cannot square to two" Unsat result

-- Check eligibility independently of how quickly the solver answers.
recognition :: IO ()
recognition = do
  let check desc expected p = do
        smt <- generateSMTBenchmarkSat p
        assertEqual desc expected ("(is_int " `isInfixOf` smt)
  check "scalar" False $ \(x :: SRational) -> x .> 1/3 .&& x .< 2/5
  check "reversed" True $ \(x :: SRational) -> 2 .== x*x
  check "cube" True $ \(x :: SRational) -> x*x*x .== 2
  check "bound" True $ quantifiedBool (\(Forall (x :: SRational)) -> x*x ./= 2)
  check "linear after cancellation" False $ \(x :: SRational) -> x*x - x*x + 3*x .== 5
  check "cancellation across sides" False $ \(x :: SRational) -> x*x + 3*x .== 5 + x*x
  check "symbolic coefficient" False $ \(x :: SRational) y -> y*x*x .== 2
  check "two variables" False $ \(x :: SRational) y -> (x+y)*(x+y) .== 2
  check "integer RHS" False $ \(x :: SRational) (n :: SInteger) -> x*x .== sFromIntegral n
  check "real RHS" False $ \(x :: SRational) (y :: SReal) -> x*x .== sRealToSRational y
  check "real" False $ \(x :: SReal) -> x*x .== 2
  check "inequalities" False $ \(x :: SRational) -> x*x .<= 2 .&& x*x .>= 2
  check "large degree" False $ \(x :: SRational) -> x^(16::Int) .== 2
  check "large coefficient" False $ \(x :: SRational) -> fromInteger (2^(256::Int))*x*x .== 2
  smt <- generateSMTBenchmarkSat $ \(x :: SRational) -> 0.5*x*x + x .== 0.25*x*x + 0.1
  assertBool "clear denominators after cancellation" $ "(is_int (* 5.0 " `isInfixOf` smt

-- For nonzero a, (a*x+b)^2 = c has a rational solution exactly when c
-- is a rational square. Check each witness with exact fractions.
polynomialRoots :: IO ()
polynomialRoots = do
  let coefficients = take 4 $ zip (randomRs (-5,5) (mkStdGen 73)) (randomRs (2,7) (mkStdGen 91))
      -- Include fractional coefficients so clearing denominators matters.
      cases = [(a,b,c) | (n,d) <- coefficients
                       , let a = fromInteger d / 3
                             b = fromInteger (2*n+1) / 5
                       , c <- [0, 1, -1, 2]]
  forM_ cases $ \(a,b,c) -> do
    let desc = show (a,b,c)
        expected = if c == 0 || c == 1 then Sat else Unsat
    runSMTWith z3 $ do
      setTimeOut 3000
      x <- sRational "x"
      let y = literal a*x + literal b
      constrain $ y*y .== literal c
      query $ do result <- checkSat
                 io $ assertEqual desc expected result
                 when (result == Sat) $ do
                   v <- getValue x
                   io $ assertEqual desc c ((a*v+b)^(2::Int))
  -- The integrality condition must not escape a negation or implication.
  forM_ [\x -> x*x ./= 2, \x -> x .== 0 .=> x*x .== 2] $ \p -> do
    result <- runSMT $ do setTimeOut 5000
                          x <- sRational "x"
                          constrain $ x .== 1.5 .&& p x
                          query checkSat
    assertEqual "fractional counterexample must remain possible" Sat result

witness :: (SRational -> SBool) -> (Rational -> Bool) -> IO ()
witness p ok = do
  r <- satWith z3{validateModel = True} $ do setTimeOut 3000
                                             p <$> sRational "x"
  assertBool (show r) $ maybe False ok (getModelValue "x" r)
  assertEqual "only the original input is visible" ["x"] (Map.keys (getModelDictionary r))

shared :: String -> Bool
shared = isInfixOf "sbv.internal.rat.den"

-- Leaving just one comparison over quotients can turn a linear problem
-- into a nonlinear one. On cvc5 1.4.2 this example then times out.
cvc5Scaling :: IO ()
cvc5Scaling = withSystemTempDirectory "sbvScaling" $ \dir -> do
  let check desc expected p = do
        let path = dir </> desc
        r <- satWith cvc5{transcript = Just path, solverSetOptions = [SetTimeOut 3000]} p
        smt <- readFile path
        assertEqual desc expected (shared smt)
        pure r
  SatResult result <- check "conditional" False $ \(x :: SRational) y ->
    y .== -x .&& 3/2 + y .<= -x - ite (x ./= 5) (1/3) (-2) .&& x .< 4
  case result of
    Unsatisfiable{} -> pure ()
    _               -> assertFailure (show (SatResult result))
  _ <- check "floor" False $ \(x :: SRational) -> x .== 1/3 .&& sRationalToSIntegerFloor x .== 0
  linear <- check "fully linear" True $ \(x :: SRational) -> x .== 1/3 .&& x .< 1
  assertBool (show linear) (modelExists linear)

literalDivision :: IO ()
literalDivision = do
  let problem = do x <- sRational "x"
                   y <- sRational "y"
                   pure $ (x+y)/2 .== 1/3 .&& (x-y)/(-(3/5)) .== 1
  smt <- generateSMTBenchmarkSat problem
  assertBool "nonzero literal divisors" (shared smt)
  forM_ [z3,cvc5] $ \cfg -> do
    r <- satWith cfg{validateModel = True, solverSetOptions = [SetTimeOut 3000]} problem
    assertEqual "division model" (Just (1%30 :: Rational), Just (19%30 :: Rational))
                                 (getModelValue "x" r, getModelValue "y" r)
  variableDivisor <- generateSMTBenchmarkSat $ \(x :: SRational) y -> x .> 0 .&& x/y .== 1
  assertBool "symbolic divisor" (not (shared variableDivisor))

linearEligibility :: IO ()
linearEligibility = do
  let check desc expected p = do smt <- generateSMTBenchmarkSat p
                                 assertEqual desc expected (shared smt)
  check "linear" True $ \(x :: SRational) y -> 3*x + y .== 5/7 .&& x .< y
  check "rounding" True $ \(x :: SRational) -> sRationalToSIntegerRoundToEven x .== 3 .&& x .> 10/3
  check "explicit logic" False $ do
    setLogic Logic_ALL
    x <- sRational "x"
    pure $ x .< 1/7
  proof <- generateSMTBenchmarkProof $ \(x :: SRational) -> x .< 1/7
  assertBool "proof benchmark uses scaling" (shared proof)
  noLogic <- generateSMTBenchmarkProof $ do
    setLogic Logic_NONE
    x <- sRational "x"
    pure $ x .< 1/7
  assertBool "Logic_NONE disables scaling" (not (shared noLogic))
  assertBool "Logic_NONE omits set-logic" (not ("(set-logic " `isInfixOf` noLogic))
  check "nonlinear" False $ \(x :: SRational) -> x .> 0 .&& x*x .== 2
  check "mixed integer" False $ \(x :: SRational) (i :: SInteger) -> x .> 0 .&& x .== sFromIntegral i
  check "mixed real" False $ \(x :: SRational) y -> x .> 0 .&& sRationalToSReal x .== y
  check "quantifier" False $ \(x :: SRational) -> x .> 0 .&& quantifiedBool (\(Forall y) -> x+y .> y)
  check "function" False $ \(x :: SRational) -> x .> 0 .&& (uninterpret "f" x :: SRational) .== 0

-- A known solution and an inconsistent equation for each set of coefficients.
-- Check the model and the observed expression with exact Haskell arithmetic.
linearEquations :: IO ()
linearEquations = forM_ [z3, cvc5] $ \cfg -> do
  let params = take 6 $ zip (randomRs (-7,7) (mkStdGen 107)) (randomRs (2,11) (mkStdGen 109))
  forM_ [(n,d,consistent) | (n,d) <- params, consistent <- [True, False]] $ \(n,d,consistent) -> do
    let a = (2*n+1) % d
        b = (n-1) % (d+1)
        f x y = a*x - (b-y)/3
        expected = f b a
    r@(SatResult status) <- satWith cfg{validateModel = True} $ do
      setTimeOut 3000
      x <- sRational "x"
      y <- sRational "y"
      let z = observe "z" $ literal a*x - (literal b-y)*literal (1%3)
      pure $ x .== literal b .&& y .== literal a .&& (if consistent then z .== literal expected else z ./= literal expected)
    case (consistent, status) of
      (True, Satisfiable{}) -> do
        assertEqual "affine model" (Just b, Just a) (getModelValue "x" r, getModelValue "y" r)
        assertEqual "unscaled observable" (Just expected) (getModelValue "z" r)
      (False, Unsatisfiable{}) -> pure ()
      _ -> assertFailure $ show (a,b,consistent) ++ ": " ++ show r

-- Check which sessions actually use the transformation, including internal
-- queries. A transcript records the declarations even if Z3 simplifies them.
linearSessions :: IO ()
linearSessions = withSystemTempDirectory "sbvLinear" $ \dir -> do
  let check desc expected action = do
        let path = dir </> desc
        _ <- action z3{transcript = Just path, solverSetOptions = [SetTimeOut 5000]}
        smt <- readFile path
        assertEqual desc expected (shared smt)
      choices = do x <- sRational "x"
                   pure $ x .== 1/3 .|| x .== 2/5
  forM_ [("sat", satWith), ("dsat", dsatWith)] $ \(desc, satCheck) ->
    check desc True $ \cfg -> do
      r <- satCheck cfg choices
      assertBool (show r) $ getModelValue "x" r `elem` [Just (1%3 :: Rational), Just (2%5)]
  forM_ [("prove", proveWith), ("dprove", dproveWith)] $ \(desc, proofCheck) ->
    check desc True $ \cfg -> do
      r <- proofCheck cfg{validateModel = True} $ do
        x <- sRational "x"
        pure $ x .== 1/3 .=> x .== 0
      assertEqual "counterexample" (Just (1%3 :: Rational)) (getModelValue "x" r)
  check "explicit" False $ \cfg -> do
    r <- satWith cfg $ setLogic Logic_ALL >> choices
    assertBool (show r) (modelExists r)
  check "config" False $ \cfg -> do
    r <- satWith cfg{solverSetOptions = SetLogic Logic_ALL : solverSetOptions cfg} choices
    assertBool (show r) (modelExists r)
  check "allSat" False $ \cfg -> do
    r <- allSatWith cfg{allSatMaxModelCount = Just 4, validateModel = True} choices
    assertEqual "block values" [Just (1%3 :: Rational), Just (2%5)] (sort $ getModelValues "x" r)
    assertBool (show r) $ not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r)
  check "concurrent" False $ \cfg -> do
    results <- satConcurrentWithAll cfg [ensureSat] choices
    assertEqual "internal query" [True] [modelExists r | (_, _, r) <- results]
  check "optimization" False $ \cfg -> do
    r <- optLexicographicWith cfg $ do x <- sRational "x"
                                       constrain $ x .== 1/3
                                       minimize "m" (sRationalToSIntegerFloor x)
    assertEqual "tracker" (Just (1%3 :: Rational)) (getModelValue "x" r)
  check "interactive" False $ \cfg -> runSMTWith cfg $ do
    x <- sRational "x"
    constrain $ x .== 1/3
    query $ do ensureSat
               push 1
               constrain $ x*x .== 1
               checkSat >>= io . assertEqual "extended" Unsat
               pop 1
               ensureSat
               getValue x >>= io . assertEqual "pop" (1%3)
               resetAssertions
               constrain $ x .== (-2)/7
               ensureSat
               getValue x >>= io . assertEqual "reset" ((-2)%7)
