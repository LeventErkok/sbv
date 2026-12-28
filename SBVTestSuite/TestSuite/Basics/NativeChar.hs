-----------------------------------------------------------------------------
-- | Character sorts, character-free strings and the remaining restricted keys.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-unused-top-binds #-}

module TestSuite.Basics.NativeChar (tests) where

import Control.Exception (evaluate, try)
import Data.List (isInfixOf)
import Data.Proxy (Proxy(..))
import qualified Data.Text as Text
import Test.Tasty.HUnit (assertEqual)

import Data.SBV.Control
import Data.SBV.Internals (SolverCapabilities(supportsChars))
import qualified Data.SBV.Char as C
import qualified Data.SBV.List as L
import qualified Data.SBV.Maybe as M
import qualified Data.SBV.RegExp as R
import qualified Data.SBV.Set as S
import qualified Data.SBV.Tuple as T
import Utils.SBVTestFramework

data Unicode
data UnicodeText

mkSymbolic [''Unicode]
mkSymbolic [''UnicodeText]

type Restricted = ArrayModel Rational Bool
type Ordinary   = ArrayModel Integer Bool

newtype Phantom a = Phantom Integer
newtype Holder a = Holder a
newtype ArrayField = ArrayField Restricted
newtype RationalKey = RationalKey Rational
data KeyTree a = KeyLeaf (ArrayModel a Bool) | KeyNode (KeyTree a) (KeyTree a)

mkSymbolic [''Phantom, ''Holder, ''ArrayField, ''RationalKey, ''KeyTree]

tests :: TestTree
tests = testGroup "Basics.NativeChar"
  [ testCase "tuple model" $ do
      result <- runSMT $ do
        t :: STuple Integer Char <- free_
        constrain $ T.fst t .== 1 .&& C.ord (T.snd t) .== 97
        query $ ensureSat >> getValue t
      assertEqual "tuple fields" (1, 'a') result
  , testCase "Just model" $ do
      result <- runSMT $ do
        t :: SMaybe Char <- free_
        constrain $ M.isJust t .&& C.ord (M.fromJust t) .== 97
        query $ ensureSat >> getValue t
      assertEqual "Just field" (Just 'a') result
    -- With the old encoding Z3 5.5.0 could supply the string "!0!".
  , testCase "tuple model with free character" $ do
      (i, c) <- runSMT $ do
        t :: STuple Integer Char <- free_
        constrain $ T.fst t .== 1
        query $ ensureSat >> getValue t
      assertEqual "integer field" 1 i
      assert $ c <= '\x2ffff'
  , testCase "Just model with free character" $ do
      value <- runSMT $ do
        t :: SMaybe Char <- free_
        constrain $ M.isJust t
        query $ ensureSat >> getValue t
      assert $ maybe False (<= '\x2ffff') value
  , testCase "mapped string model" $ do
      result <- runSMT $ do
        s <- sString_
        constrain $ s .== "ABC"
        mapped <- sString_
        constrain $ mapped .== L.map (C.chr . (+ 1) . C.ord) s
        query $ ensureSat >> getValue mapped
      assertEqual "mapped characters" "BCD" result
  , testCase "unevaluated seq.map model" mappedModel
  , testCase "native SMT" nativeSMT
  , testCase "boundary characters" $ do
      let chars = ['\NUL', '\xff', '\x100', '\x10000', '\x2ffff']
      values <- runSMT $ do
        cs <- mapM (\c -> do x <- sChar_
                             constrain $ x .== literal c
                             pure x) chars
        query $ do
          ensureSat
          mapM (\c -> (,,) <$> getValue c <*> getValue (C.ord c) <*> getValue (L.singleton c)) cs
      assertEqual "character, code, singleton" [(c, toInteger (Prelude.fromEnum c), [c]) | c <- chars] values
  , testCase "character ordering" $ check z3 Unsat $ do
      a <- sChar_
      b <- sChar_
      constrain $ a .== literal '\xff' .&& b .== literal '\x10000'
      pure $ sNot (a .< b .&& b .> a .&& a .<= b .&& b .>= a)
  , testCase "round trip through chr" $ check z3 Unsat $ do
      i <- sInteger_
      constrain $ i .>= 0 .&& i .<= 196607
      pure $ C.ord (C.chr i) ./= i
  , testCase "round trip through ord" $ check z3 Unsat $ do
      c <- sChar_
      pure $ C.chr (C.ord c) ./= c
  , literalChr
  , testCase "out of bounds depends on string and index" $ check z3 Sat $
      pure $ distinct [L.elemAt ("a" :: SString) 2, L.elemAt "a" 3, L.elemAt "b" 2]
  , testCase "out of bounds congruence" $ check z3 Unsat $ do
      s <- sString_
      t <- sString_
      i <- sInteger_
      j <- sInteger_
      constrain $ s .== t .&& i .== j .&& i .< 0
      pure $ L.elemAt s i ./= L.elemAt t j
  , testCase "invalid chr depends on the original code" $ do
      result <- sat $ \(i :: SInteger) j -> i .== (-1) .&& j .== 196608 .&& C.chr i ./= C.chr j
      modelExists result @? show result
      null (getModelUIFuns result) @? show result
  , testCase "invalid chr congruence" $ check z3 Unsat $ do
      i <- sInteger_
      j <- sInteger_
      constrain $ i .== j .&& i .> 196607
      pure $ C.chr i ./= C.chr j
  , testCase "character set model" $ setModel S.full "U" sTrue
  , testCase "complement model" $ setModel (S.complement (S.singleton (literal 'a'))) "U - {'a'}" sFalse
  , testCase "literal above maximum" $ expectSBVError ["Character constant is out of range", "196608"] $
      evaluate $ length $ show (literal '\x30000')
  , testCase "reserved Unicode" $ expectSBVError ["reserved", "Unicode"] $
      generateSMTBenchmarkSat (\(x :: SUnicode) y -> x ./= y) >>= evaluate . length
  , testCase "nearby sort" $ assertIsSat $ \(x :: SUnicodeText) y -> x ./= y
  , testCase "character capability disabled on Z3" $ do
      let backend = solver z3
          cfg = z3{solver = backend{capabilities = (capabilities backend){supportsChars = False}}}
      expectSBVError ["Z3", "does not support symbolic characters"] $ status cfg $ sChar_ >> pure sTrue
  , testCase "explicit logic with character" $ check z3 Sat $ do
      setLogic Logic_ALL
      c <- sChar_
      pure $ c .== literal 'a'
  , testGroup "string measures" stringMeasures
  , testGroup "cvc5" cvc5Tests
  , testGroup "keys" keyTests
  ]

literalChr :: TestTree
literalChr = testGroup "literalChr"
  [ testCase "valid endpoints fold" $ do
      assertEqual "minimum" (Just '\NUL')    (unliteral (C.chr 0))
      assertEqual "maximum" (Just '\x2ffff') (unliteral (C.chr 0x2ffff))
  , testCase "negative" $ assertEqual "chr (-1)" Nothing (unliteral (C.chr (-1)))
  , testCase "above SMT range" $ assertEqual "chr 0x30000" Nothing (unliteral (C.chr 0x30000))
  , testCase "beyond Int" $ assertEqual "chr (2^64 + 65)" Nothing (unliteral (C.chr large))
  , testCase "invalid codes can differ" $ check z3 Sat $
      pure $ distinct [C.chr (-1), C.chr 0x30000, C.chr large, literal 'A']
  , testCase "agrees with symbolic input" $ check z3 Unsat $ do
      i <- sInteger_
      pure $ i .== large .&& C.chr i ./= C.chr large
  ]
 where large = literal (2 ^ (64 :: Int) + 65)

-- Keep the input symbolic so the folds generate recursive SMT definitions.
stringMeasures :: [TestTree]
stringMeasures =
  [ testCase "foldr" $ onString "12" $ \s -> L.foldr digit 0 s .== (21 :: SInteger)
  , testCase "foldl" $ onString "12" $ \s -> L.foldl (flip digit) 0 s .== (12 :: SInteger)
  , testCase "foldr with two environments" $ twoEnvs $ \target -> L.foldr (Closure target found) sFalse
  , testCase "foldl with two environments" $ twoEnvs $ \target -> L.foldl (Closure target (flip . found)) sFalse
  , testCase "all" $ onString "1a" $ sNot . L.all C.isDigit
  , testCase "any" $ onString "a1" $ L.any C.isDigit
  , testCase "empty string" $ onString "" $ \s -> L.all C.isDigit s .&& sNot (L.any C.isDigit s)
  , testCase "whole strings on cvc5" $ check cvc5 Unsat $ do
      s <- sString_
      constrain $ s .== "ab"
      pure $ count (T.tuple (sTrue, s)) ./= 2
  , testCase "unchanged string" $
      expectSBVError ["Cannot determine a termination measure", "length arg1._2"] $
        status z3 $ stuck <$> free_
  ]
 where
  onString input f = check z3 Unsat $ do
    s <- sString_
    constrain $ s .== input
    pure $ sNot (f s)
  digit :: SChar -> SInteger -> SInteger
  digit c n = 10 * n + C.ord c - C.ord (literal '0')
  twoEnvs member = onString "a2" $ \s -> member (literal '2') s .&& sNot (member (literal 'z') s)
  found :: SChar -> SChar -> SBool -> SBool
  found target c acc = c .== target .|| acc
  count :: STuple Bool String -> SInteger
  count = smtFunction "count" $ \p ->
    let s = T.snd p in ite (L.null s) 0 (1 + count (T.tuple (T.fst p, L.tail s)))
  stuck :: STuple Bool String -> SBool
  stuck = smtFunction "stuck" $ \p -> ite (L.null (T.snd p)) (T.fst p) (stuck p)

nativeSMT :: Assertion
nativeSMT = do
  smt <- generateSMTBenchmarkSat $ \(a :: SArray Char Bool) (s :: SString) i c ->
           readArray a c .&& c .< literal 'A' .&& C.ord c .== i .&& L.elemAt s i .== C.chr i
  let required = ["(Array Unicode Bool)", "(_ Char 65)", "(str.< (seq.unit ", "(str.to_code (seq.unit "
                 ,"(seq.nth (str.from_code ", "(declare-fun |sbv.internal.chrOutOfRange| (Int) Unicode)"]
      forbidden = ["char.", "strAtOutOfBounds", "str.len", "forall", "lambda"]
  mapM_ (\term -> term `isInfixOf` smt @? ("Missing " ++ term ++ "\n" ++ smt)) required
  mapM_ (\term -> not (term `isInfixOf` smt) @? ("Unexpected " ++ term ++ "\n" ++ smt)) forbidden

setModel :: SSet Char -> String -> SBool -> Assertion
setModel input expected includesA = do
  value <- runSMT $ do
    s <- free_
    constrain $ s .== input
    query $ ensureSat >> getValue s
  assertEqual "decoded set" expected (show value)
  assertIsThm $ \(c :: SChar) -> S.member c (literal value) .== (includesA .|| c ./= literal 'a')

-- Z3 5.5.0 can leave seq.map in the reply. Supply a definition for the
-- string variable so that getValue sees the actual solver response.
mappedModel :: Assertion
mappedModel = do
  let backend = solver z3
      define = Text.replace "(declare-fun s0 () String)"
                            "(define-fun s0 () String (seq.map (lambda ((x Unicode)) (_ Char 65)) \"abc\"))"
      cfg = z3{solver = backend{preprocess = define . preprocess backend}}
  result <- try $ runSMTWith cfg $ do
    setLogic Logic_ALL
    s <- sString "mapped"
    query $ ensureSat >> getValue s
  case result of
    Right s -> assertFailure $ "Expected an unevaluated seq.map diagnostic, got " ++ show s
    Left e  -> do
      maybe False (isInfixOf "seq.map") (sbvExceptionReceived e) @? show e
      maybe False (isInfixOf "SString") (sbvExceptionExpected e) @? show e

-- Keep the successful controls independent of the rejection tests.
cvc5Tests :: [TestTree]
cvc5Tests =
  [ testCase "string declaration" $ check cvc5 Sat $ sString_ >> pure sTrue
  , testCase "character declaration" $ reject $ sChar_ >> pure sTrue
  , testCase "string field" $ check cvc5 Sat $ M.isJust <$> (free_ :: Symbolic (SMaybe String))
  , testCase "character field" $ reject $ M.isJust <$> (free_ :: Symbolic (SMaybe Char))
  , testCase "string binder" $ check cvc5 Sat $ pure $ quantifiedBool $ \(Exists (s :: SString)) -> s .== "A"
  , testCase "character binder" $ reject $ pure $ quantifiedBool $ \(Exists (c :: SChar)) -> c .== literal 'A'
  , testCase "string signature" $ check cvc5 Sat $ pure $ (uninterpret "f" :: SInteger -> SString) 0 .== "A"
  , testCase "character signature" $ reject $ pure $ (uninterpret "f" :: SInteger -> SChar) 0 .== literal 'A'
  , testCase "late string" $ late (freshVar_ :: Query SString)
  , testCase "late character" $ expectCharRejection $ late (freshVar_ :: Query SChar)
  , testCase "explicit string logic" $ check cvc5 Sat $ do
      setLogic QF_S
      s <- sString_
      pure $ s .== "a"
  , testCase "explicit logic cannot enable characters" $ reject $ do
      setLogic Logic_ALL
      b <- sBool_
      pure $ L.singleton (ite b (literal 'a') (literal 'b')) .== "a"
  , testCase "late string definition" $ checkLate $ smtFunction "firstSlice" (`L.listToListAt` 0)
  , testCase "late character inside definition" $ expectCharRejection $
      checkLate $ smtFunction "firstChar" (L.singleton . L.head)
  , testCase "construction" $ strings $ \s -> (s L.++ L.nil) .== "123" .&& s .< "124" .&& L.listEq s "123"
  , testCase "slices" $ strings $ \s ->
      let (a, b) = L.splitAt 1 s
      in sAnd [L.length s .== 3, sNot (L.null s), L.tail s .== "23", L.init s .== "12"
              ,L.take 1 s .== "1", L.drop 1 s .== "23", a .== "1", b .== "23"
              ,L.subList s 1 2 .== "23", L.listToListAt s 1 .== "2"]
  , testCase "search" $ strings $ \s ->
      sAnd [L.isPrefixOf "1" s, L.isSuffixOf "3" s, L.isInfixOf "2" s
           ,L.indexOf s "2" .== 1, L.offsetIndexOf s "3" 1 .== 2, L.replace s "2" "X" .== "1X3"]
  , testCase "regex" $ strings $ \s -> R.match s (R.Literal "123")
  , testCase "literal elem" $ strings $ L.elem (literal '2')
  , testCase "concat whole strings" $ check cvc5 Unsat $ do
      xs :: SList String <- free_
      constrain $ xs .== literal ["1", "23"]
      pure $ L.concat xs ./= "123"
  , testCase "symbolic elem" $ reject $ L.elem <$> sChar_ <*> sString_
  , testGroup "character terms"
      [ testCase nm $ reject $ f <$> sString_
      | (nm, f) <- [ ("elemAt", \s -> L.elemAt s 0 .== literal 'A')
                     , ("reverse", \s -> L.reverse s .== "A")
                     , ("map", \s -> L.map C.toUpperL1 s .== "A")
                     , ("filter", \s -> L.filter C.isDigit s .== "1")
                     , ("foldl", \s -> L.foldl (\(n :: SInteger) (c :: SChar) -> n + C.ord c) 0 s .== (1 :: SInteger))
                     , ("foldr", \s -> L.foldr (\(c :: SChar) (n :: SInteger) -> C.ord c + n) 0 s .== (1 :: SInteger))
                     , ("all", L.all C.isDigit)
                     , ("any", L.any C.isDigit)
                     ]]
  ]
 where
  reject = expectCharRejection . status cvc5
  strings f = check cvc5 Unsat $ do
    s <- sString_
    constrain $ s .== "123"
    pure $ sNot (f s)
  late var = do
    r <- runSMTWith cvc5 $ query $ ensureSat >> var >> checkSat
    assertEqual "after late declaration" Sat r
  checkLate :: (SString -> SString) -> Assertion
  checkLate f = do
    r <- runSMTWith cvc5 $ do
      s <- sString_
      constrain $ s .== "abc"
      query $ do
        ensureSat
        constrain $ f s ./= "a"
        checkSat
    assertEqual "first character" Unsat r

check :: SMTConfig -> CheckSatResult -> Symbolic SBool -> Assertion
check cfg expected p = status cfg p >>= assertEqual "solver status" expected

status :: SMTConfig -> Symbolic SBool -> IO CheckSatResult
status cfg p = runSMTWith cfg $ do
  setTimeOut 5000
  p >>= constrain
  query checkSat

keyTests :: [TestTree]
keyTests =
  [ testCase "concrete Rational key" $ do
      let key = 5 / 3 :: SRational
      assertEqual "concrete read" (Just True) $ unliteral $ readArray (writeArray (constArray sFalse) key sTrue) key
  , testCase "ordinary Float" $ check z3 Sat $ do
      a :: SArray Float Bool <- free_
      pure $ readArray a 1
  , testCase "set of floats" $ expectIndexRejection "Float" $ runSMT $ do
      _ :: SArray (RCSet Float) Bool <- free_
      query checkSat
  , testCase "list of rationals" $ expectIndexRejection "Rational" $ runSMT $ do
      _ :: SArray [Rational] Bool <- free_
      query checkSat
  , testCase "set of rationals" $ expectIndexRejection "Rational" $ runSMT $ do
      _ :: SArray (RCSet Rational) Bool <- free_
      query checkSat
  , testCase "nested array" $ expectIndexRejection "Rational" $ runSMT $ do
      _ :: SArray Integer (ArrayModel Rational Bool) <- free_
      query checkSat
  , testCase "phantom array parameter" $ check z3 Sat $ do
      x <- free_ @(Phantom Restricted)
      pure $ getPhantom_1 x .== 7
  , testCase "registration without SMT emission" $ runSMT $ registerType (Proxy @Restricted)
  , testCase "benchmark emission" $ expectIndexRejection "Rational" $
      generateSMTBenchmarkSat (\(a :: SBV Restricted) -> readArray a 1) >>= evaluate . length
  , testCase "recursive ADT with ordinary keys" $ check z3 Sat $ do
      registerType (Proxy @(KeyTree Integer))
      pure sTrue
  , testCase "recursive ADT with restricted keys" $ expectIndexRejection "Rational" $ runSMT $ do
      registerType (Proxy @(KeyTree Rational))
      query checkSat
  , testCase "phantom then actual array" $ expectIndexRejection "Rational" $ runSMT $ do
      registerType (Proxy @(Phantom Restricted))
      registerType (Proxy @Restricted)
      query checkSat
  , testCase "restricted key inside definition" $ expectIndexRejection "Rational" $ runSMT $ do
      let table = listArray [(1, True)] False :: SBV Restricted
      registerFunction $ smtFunction "lookupKey" (readArray table)
      query checkSat
  , testCase "ordinary stored array" $ check z3 Sat $ do
      x <- free_ @(Holder Ordinary)
      pure $ readArray (getHolder_1 x) 1
  , testCase "ordinary then restricted" $ expectIndexRejection "Rational" $ runSMT $ do
      registerType (Proxy @(Holder Ordinary))
      registerType (Proxy @(Holder Restricted))
      query checkSat
  , testCase "restricted then ordinary" $ expectIndexRejection "Rational" $ runSMT $ do
      registerType (Proxy @(Holder Restricted))
      registerType (Proxy @(Holder Ordinary))
      query checkSat
  , testCase "late restricted instance" $ expectIndexRejection "Rational" $ runSMT $ do
      registerType (Proxy @(Holder Ordinary))
      query $ do
        ensureSat
        registerType (Proxy @(Holder Restricted))
        checkSat
  , testCase "function argument" $ expectIndexRejection "Rational" $ runSMT $ do
      registerFunction (uninterpret "accept" :: SBV Restricted -> SBool)
      query checkSat
  , testCase "function result" $ expectIndexRejection "Rational" $ runSMT $ do
      registerFunction (uninterpret "produce" :: SInteger -> SBV Restricted)
      query checkSat
  , testCase "defined function parameter" $ expectIndexRejection "Rational" $ runSMT $ do
      registerFunction $ smtFunction "readAtOne" $ \(a :: SArray Rational Bool) -> readArray a 1
      query checkSat
  , testCase "quantifier binder" $ expectIndexRejection "Rational" $ runSMT $ do
      constrain $ \(Exists (a :: SBV Restricted)) -> readArray a 1
      query checkSat
  , testCase "fixed array field" $ expectIndexRejection "ArrayField" $ runSMT $ do
      _ <- free_ @ArrayField
      query checkSat
  , testCase "ADT key with Rational field" $ expectIndexRejection "Rational" $ runSMT $ do
      _ :: SArray RationalKey Bool <- free_
      query checkSat
  , testCase "array key with Rational elements" $ expectIndexRejection "Rational" $ runSMT $ do
      _ :: SArray (ArrayModel Integer Rational) Bool <- free_
      query checkSat
  , testCase "late Rational key" $ expectIndexRejection "Rational" $ runSMTWith cvc5 $ query $ do
      ensureSat
      _ :: SArray Rational Bool <- freshVar_
      checkSat
  , testCase "late Integer key" $ do
      result <- runSMTWith cvc5 $ query $ do
        ensureSat
        a :: SArray Integer Rational <- freshVar_
        constrain $ readArray (writeArray a 1 2) 1 ./= 2
        checkSat
      assertEqual "late read after write" Unsat result
  , testCase "Rational set" $ check z3 Unsat $ do
      s :: SSet Rational <- free_
      pure $ S.notMember 1 (S.insert 1 s)
  ] ++ [testGroup nm
         [ testCase "Rational key" $ expectIndexRejection "Rational" $ status cfg $ do
              a :: SArray Rational Bool <- free_
              pure $ readArray a 1
         , testCase "Integer key and Rational value" $ check cfg Unsat $ do
              a :: SArray Integer Rational <- free_
              pure $ readArray (writeArray a 1 2) 1 ./= 2
         ] | (nm, cfg) <- [("Z3", z3), ("cvc5", cvc5)]]
