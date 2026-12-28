-----------------------------------------------------------------------------
-- | Extensionality at character keys, including observations through other types.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Arrays.Extensionality (tests) where

import Control.Monad (when)
import Data.List (sort)
import Data.Maybe (fromMaybe)
import Data.Proxy (Proxy(..))
import Test.Tasty.HUnit (assertBool, assertEqual)

import Data.SBV.Control
import qualified Data.SBV.Either as E
import qualified Data.SBV.Set    as S
import qualified Data.SBV.List   as L
import qualified Data.SBV.Maybe  as M
import qualified Data.SBV.Tuple  as T
import Utils.SBVTestFramework

type C = ArrayModel Char Bool

-- These agree at every character. With String keys they differ at "".
one, always :: SBV C
one    = lambdaArray (\c -> L.length (L.singleton c) .== 1)
always = constArray sTrue

tests :: TestTree
tests = testGroup "Arrays.Extensionality"
  [ testCase "equal on characters" $ assertIsThm $ one .== always
  , testCase "no spurious difference" $ assertIsntSat $ one ./= always
  , testCase "strong equality" $ assertIsThm $ one .=== always
  , testCase "distinct" $ assertIsntSat $ distinct [one, always, constArray sFalse]
  , testCase "valid difference" $ assertIsThm $ writeArray always (literal 'z') sFalse ./= one
  , testCase "free arrays" $ do
      result <- runSMT $ do
        a <- sArray "a" :: Symbolic (SBV C)
        b <- sArray "b"
        constrain $ \(Forall k) -> readArray a k .== readArray b k
        constrain $ a ./= b
        query checkSat
      assertEqual "reads determine identity" Unsat result
  , testCase "literal stores" $ do
      let a = listArray [('x', False), ('x', True)] True :: SBV C
          b = listArray [('x', False)] True :: SBV C
      assertEqual "last write wins" (Just True) (unliteral (a .== b))
      assertIsThm $ \(x :: SBV C) -> x .== a .=> x .== b
  , testCase "array elements" $ assertIsThm $ (constArray one :: SArray Integer C) .== constArray always
  , testCase "character in key" $ assertIsThm $
      (lambdaArray (\k -> L.length (L.singleton (T.fst k)) .== 1) :: SArray (Char, Bool) Bool) .== constArray sTrue
  , testCase "array keys" $ assertIsThm $ readArray (writeArray (constArray sFalse) one sTrue) always
  , testCase "literal array keys" $ assertIsThm $ readArray table one
  , testCase "composite keys" $ assertIsThm $ readArray pairs (T.tuple (one, sTrue))
  , testCase "quantified keys" $ checkKeys $ \a b -> quantifiedBool (\(Forall k) -> readArray a k .== readArray b k)
  , testCase "lambda-bound keys" $ checkKeys $ \a b -> lambdaArray (readArray a) .== lambdaArray (readArray b)
  , testCase "opaque function" $ assertIsThm $ predicate one .== predicate always
  , testCase "defined function" $ assertIsThm $ same one always
  , testCase "tuple" $ assertIsThm $ T.tuple (one, sFalse) .== T.tuple (always, sFalse)
  , testCase "Just" $ assertIsThm $ M.sJust one .== M.sJust always
  , testCase "partial selector" $ assertIsThm $ left one .== left always
  , testCase "late partial selector" $ do
      result <- runSMT $ query $ do
        ensureSat
        constrain $ left one ./= left always
        checkSat
      assertEqual "late selector congruence" Unsat result
  , testCase "model has a valid witness" modelWitness
  , testCase "model after equality" equalModels
  , testCase "model with two reads in a query" queryModels
  , testCase "model inside a tuple" $ do
      values <- compositeModels $ \a -> T.tuple (a, literal (9 :: Integer))
      mapM_ (\(a, n) -> assertEqual "tuple field" 9 n >> checkReads [('x', 5)] a) values
  , testCase "model inside Just" $ do
      values <- compositeModels M.sJust
      mapM_ (maybe (assertFailure "expected Just") (checkReads [('x', 5)])) values
  , testCase "values of distinct UF applications" $ do
      let p = uninterpret "predA" :: SArray Char Integer -> SBool
      (x, y) <- runSMT $ do
        a <- sArray "a"
        b <- sArray "b"
        constrain $ p a ./= p b
        query $ do
          ensureSat
          (,) <$> getValue (p a) <*> getValue (p b)
      assertBool "function values should differ" (x /= y)
  , testCase "allSat blocking" $ enumerate False
  , testCase "allSat blocking with quantifiers" $ enumerate True
  , testCase "list equality" $ assertIsThm $ L.singleton one .== L.singleton always
  , testCase "partial list access" $ assertIsThm $ outOfBounds one .== outOfBounds always
  , testCase "head of uncons" $ assertIsThm $ fst (L.uncons (L.singleton one)) .== always
  , testCase "guarded by user" $ assertIsThm $ \(xs :: SList C) ->
      xs .== L.singleton one .=> (L.null xs .|| L.last xs .== always)
  , testCase "character complement" $ assertIsThm $ \(c :: SChar) d ->
      S.member c (S.complement (S.singleton d)) .<=> c ./= d
  , testCase "set operations" $ assertIsThm $ \(s :: SSet Char) c ->
      S.member c (S.insert c s) .&& S.notMember c (S.delete c s)
  , testCase "set keys" $ assertIsThm $ \(c :: SChar) ->
      readArray (writeArray (constArray sFalse) (S.singleton c) sTrue) (S.insert c S.empty)
  ]
 where
  predicate = uninterpret "predicate" :: SBV C -> SBool
  same = smtFunction "same" ((.==) :: SBV C -> SBV C -> SBool)
  left a = E.fromLeft (E.sRight a :: SEither Bool C)
  outOfBounds a = T.fst $ L.elemAt (L.singleton (T.tuple (sTrue, a))) 1
  table = listArray [(ArrayModel [] True, True)] False :: SArray C Bool
  pairs = listArray [((ArrayModel [] True, True), True)] False :: SArray (C, Bool) Bool

-- Check the status directly. An invalid model must never mask a wrong Sat.
checkKeys :: (SArray C Bool -> SArray C Bool -> SBool) -> Assertion
checkKeys agree = do
  result <- runSMT $ do
    a <- sArray "a"
    b <- sArray "b"
    k <- free_
    constrain $ agree a b
    constrain $ readArray a k ./= readArray b k
    query checkSat
  assertEqual "agreement includes the free key" Unsat result

-- The redundant quantifier selects the second blocking algorithm. A limit
-- above the exact count guards against repeatedly returning the same model.
enumerate :: Bool -> Assertion
enumerate quantified = do
  r <- allSatWith z3{allSatMaxModelCount = Just 3} $ do
    a <- sArray "a" :: Symbolic (SBV C)
    when quantified $ constrain $ \(Forall c) -> readArray a c .== readArray a (literal 'x')
    pure $ a .== always .|| a .== constArray sFalse
  let values = [fromMaybe d (lookup 'x' xs) | m <- allSatResults r, Just (ArrayModel xs d) <- [getModelValue "a" m]]
  assertBool "incomplete enumeration" $ not (allSatMaxModelCountReached r || allSatSolverReturnedUnknown r || allSatSolverReturnedDSat r)
  assertEqual "number of models" 2 (length (allSatResults r))
  assertEqual "both constant arrays" [False, True] (sort values)

-- Check reads on both models regardless of the chosen syntax.
equalModels :: Assertion
equalModels = do
  r <- sat $ do
    a <- sArray "a" :: Symbolic (SArray Char Integer)
    b <- sArray "b"
    pure $ a .== b .&& readArray a (literal 'x') .== 5
  case (getModelValue "a" r, getModelValue "b" r) of
    (Just a, Just b) -> mapM_ (checkReads [('x', 5)]) [a, b]
    _ -> assertFailure $ show r

queryModels :: Assertion
queryModels = do
  let readsAt = [('x', 5), ('y', 7)]
  models <- runSMT $ do
    a <- sArray "a" :: Symbolic (SArray Char Integer)
    b <- sArray "b"
    constrain $ a .== b
    mapM_ (\(k,v) -> constrain $ readArray a (literal k) .== literal v) readsAt
    query $ ensureSat >> mapM getValue [a, b]
  mapM_ (checkReads readsAt) models

-- Trigger a model via direct equality, then request the whole
-- composite so the decoder must process its array field.
compositeModels :: forall a. SymVal a => (SArray Char Integer -> SBV a) -> IO [a]
compositeModels wrap = runSMT $ do
  registerType (Proxy :: Proxy a)
  a <- sArray "a"
  b <- sArray "b"
  constrain $ a .== b .&& readArray a (literal 'x') .== 5
  query $ ensureSat >> mapM (getValue . wrap) [a, b]

checkReads :: [(Char, Integer)] -> ArrayModel Char Integer -> Assertion
checkReads expected (ArrayModel xs d) = mapM_ check expected
  where check (k, v) = assertEqual (show k) v (fromMaybe d (lookup k xs))

modelWitness :: Assertion
modelWitness = do
  r <- satWith z3{validateModel = True} $ do
    a <- sArray "a" :: Symbolic (SArray Char Integer)
    b <- sArray "b"
    pure $ a ./= b
  case (getModelValue "a" r, getModelValue "b" r) of
    (Just a, Just b) -> assertBool "models agree at all valid keys" (different a b)
    _ -> assertFailure $ show r
 where
  different :: ArrayModel Char Integer -> ArrayModel Char Integer -> Bool
  different (ArrayModel xs x) (ArrayModel ys y) =
    any (\c -> fromMaybe x (lookup c xs) /= fromMaybe y (lookup c ys))
        (map fst xs ++ map fst ys ++ take (1 + length xs + length ys) ['\0' .. '\x2ffff'])
