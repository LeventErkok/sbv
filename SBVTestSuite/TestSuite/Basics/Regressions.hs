-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Regressions
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- A collection of problems found by review, each of which used to produce a wrong answer:
-- A false proof, a model that is not a value of its type, or a result that differs
-- between the concrete and the symbolic versions of the same computation.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-unused-top-binds #-}

module TestSuite.Basics.Regressions(tests) where

import Utils.SBVTestFramework

import Data.SBV.Control
import Data.SBV.Internals (SBV(..), needsValidity, showTDiff)
import Data.Proxy (Proxy(..))
import Data.SBV.Tools.BMC (bmcCover, bmcRefute)
import Data.SBV.Tools.BVOptimize (maxBV)

import qualified Data.SBV.Char    as C
import qualified Data.SBV.Dynamic as D
import qualified Data.SBV.List    as L
import qualified Data.SBV.RegExp  as R
import qualified Data.SBV.Set     as S
import qualified Data.SBV.Maybe   as M
import qualified Data.SBV.Either  as E
import Data.SBV.Tuple ((^.), _1, tuple, untuple)

import Control.Monad (forM_)
import Control.Monad.Except (catchError)
import Test.Tasty.HUnit (assertEqual)

import Control.Exception (try, evaluate, SomeException)
import Data.List         (isInfixOf, isPrefixOf)
import Data.List.NonEmpty (NonEmpty(..))
import qualified System.Timeout as Timeout
import System.FilePath   ((</>))
import System.IO.Temp    (withSystemTempDirectory)

-- | A type with a field to vary between Char and Rational, and a nested ADT.
data Tag r = Tag r (Maybe Bool)

mkSymbolic [''Tag]

-- | A type that takes a parameter, to nest in itself: Not a recursive type. It has one constructor, so there is
-- no other way to make a value of it than to go through the parameter.
data Wrap a = Wrap a Integer

mkSymbolic [''Wrap]

-- | The second field nests a type in itself.
data Tag2 r = Tag2 r (Wrap (Wrap Bool))

mkSymbolic [''Tag2]

-- | A type nested in itself nine deep, as a type and as a field
type Wrap9 a = Wrap (Wrap (Wrap (Wrap (Wrap (Wrap (Wrap (Wrap (Wrap a))))))))

data Tag9 r = Tag9 r (Wrap9 Bool)

mkSymbolic [''Tag9]

-- | The same type used nine deep next to a short use of it, in either order; and nine deep around a parameter
data ShortFirst r = ShortFirst r (Wrap Integer) (Wrap9 Bool)
data LongFirst  r = LongFirst  r (Wrap9 Bool) (Wrap Integer)
data Param      r a = Param r (Wrap9 a)

mkSymbolic [''ShortFirst]
mkSymbolic [''LongFirst]
mkSymbolic [''Param]

-- | A recursive type with a character, where the first constructor leads back to the type
data Tr = TrF Tr Tr | TrL Char

mkSymbolic [''Tr]

-- Recursive restrictions, including mutual recursion and recursion through a list.
data Branch a = Tip a | Split (Branch a) (Branch a)
data Grove a = Grove a [Grove a] | Bare
data Rose = Rose Rational [Rose]
data EvenTree = EvenLeaf Rational | EvenNode OddTree
data OddTree = OddNode EvenTree | OddLeaf

mkSymbolic [''Branch, ''Grove, ''Rose, ''EvenTree, ''OddTree]

-- A constructor must reconstruct its argument from the checked fields.
badTr :: SBV Tr -> SBool
badTr x = isTrF x .&& x ./= sTrF (getTrF_1 x) (getTrF_2 x)

badBranch :: SBV (Branch Rational) -> SBool
badBranch x = isSplit x .&& x ./= sSplit (getSplit_1 x) (getSplit_2 x)

-- An unknown answer (including a timeout) must not count as a proof.
checkUnsat :: SMTConfig -> Symbolic SBool -> Assertion
checkUnsat cfg prop = do
   r <- runSMTWith cfg $ do
           setTimeOut 5000
           prop >>= constrain
           query checkSat
   r `showsAs` "Unsat"


-- | A recursive type that uses itself at a larger type each time, so no instance of it ever repeats
data Grow a = Grow (Grow (a, a)) Integer | Stop Rational

mkSymbolic [''Grow]

-- | A recursive type that uses itself at another type, but only once: After one step the type repeats. Nested in itself nine deep.
data Stable r a b = End r a b | Next a (Stable r a (a, a))

mkSymbolic [''Stable]

type St r a  = Stable r a Bool
type St9 r a = St r (St r (St r (St r (St r (St r (St r (St r (St r a))))))))

-- | Two types that are recursive with each other, where only the second one grows: The way back to the first is at a fixed type.
-- Even a deeply nested use of the first must be rejected because it reaches the second.
data Outer a = OutEnd Rational a | OutStep a (Inner a)
data Inner b = InStep (Inner (b, b)) | InEnd Rational b | Back (Outer Bool)

mkSymbolic [''Outer, ''Inner]

type Outer9 a = Outer (Outer (Outer (Outer (Outer (Outer (Outer (Outer (Outer a))))))))

-- | A float inside an ADT, and that ADT inside another: Used to check that sets of these are not accepted.
data NumF = NumF Float | NoNumF deriving (Eq, Ord)
data BoxF = BoxF NumF  | NoBoxF deriving (Eq, Ord)

mkSymbolic [''NumF]
mkSymbolic [''BoxF]

-- The parameter of Loop is passed around forever, but never stored. Keep stores it.
data Loop a = Step (Loop (a, a)) Integer | Done
data Keep a = More (Keep (a, a)) a | KeepEnd
data Nest a = Again (Nest (a, a)) | Only a
newtype Pass a = Pass (Loop a)
newtype Store a = Store (Keep a)

mkSymbolic [''Loop, ''Keep, ''Nest, ''Pass, ''Store]

newtype Letter = Letter Char deriving (Eq, Ord)
newtype Packet = Packet Letter deriving (Eq, Ord)
newtype Fraction = Fraction Rational deriving (Eq, Ord)
newtype Invoice = Invoice Fraction deriving (Eq, Ord)
newtype FloatBag = FloatBag (RCSet Float)
newtype Collection = Collection FloatBag
data Mixed a = Mixed (Wrap Integer) (Wrap (Wrap a)) | Missing

mkSymbolic [''Letter, ''Packet, ''Fraction, ''Invoice, ''FloatBag, ''Collection, ''Mixed]

-- Look for an invalid value by reconstructing it using a checked accessor.
badPacket :: SBV Packet -> SBool
badPacket x = x ./= sPacket (getPacket_1 x)

badInvoice :: SBV Invoice -> SBool
badInvoice x = x ./= sInvoice (getInvoice_1 x)

badMixed :: SymVal a => SBV (Mixed a) -> SBool
badMixed x = isMixed x .&& x ./= sMixed (getMixed_1 x) (getMixed_2 x)

badAccess :: SymVal a => Proxy a -> SArray Integer a -> SBool
badAccess _ a = readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0

-- The gold cases below check Z3 on characters and cvc5 on rationals.
-- Complete the matrix separately so a diagnostic cannot hide a failed proof.
accessors :: (SymVal a, SymVal b) => String -> Proxy a -> Proxy b -> TestTree
accessors nm chars rats = testGroup nm
  [ testCase "Char cvc5" $ expectCharRejection $ satWith cvc5 (badAccess chars)
  , testCase "Rational Z3" $ checkUnsat z3 $ badAccess rats <$> free_
  ]

-- Test the diagnostic, without depending on the printed model or the call stack.
rejects :: String -> IO a -> Assertion
rejects msg act = do
   res <- try act
   case res of
     Left (e :: SomeException) -> (msg `isInfixOf` show e) @? show e
     Right _                   -> assertFailure $ "Expected rejection: " ++ msg

-- | Run a computation, the gold file shows what it produced, or how it was rejected.
run :: TestName -> IO String -> TestTree
run nm act = goldenString nm $ do
   res <- try (act >>= \s -> evaluate (length s) >> pure s)
   pure $ case res of
            Left (e :: SomeException) -> "REJECTED:\n" ++ show e ++ "\n"
            Right r                   -> "RESULT:\n"   ++ r      ++ "\n"

-- | Show the value an expression has when its symbolic inputs are fixed by the solver
valueOf :: SymVal a => (SBV a -> SBool) -> IO String
valueOf f = show <$> satWith z3 f

-- | Enumeration with declaration order different from alphabetical order.
data Priority = Low | Medium | High deriving (Eq, Ord, Show)
mkSymbolic [''Priority]

-- A recursive field is smaller only under the corresponding constructor guard.
data A = A Integer | B Integer | C A A deriving Show
mkSymbolic [''A]

mutualADT :: TestTree
mutualADT = testGroup "mutual ADT termination"
  [ testCase "unchanged cross call" $ reject bad
  , testCase "unguarded field" $ reject unsafe
  , testCase "guarded fields" $ bounded $ check good
  , testCase "unchanged extra argument" $ reject (`two` 0)
  , testCase "decreasing extra argument" $ bounded $ check (`count` 0)
  ]
  where bad, badH, unsafe, unsafeH, good, goodH :: SA -> SInteger
        bad     = smtFunction "ind"     $ \a -> ite (isC a) (bad (getC_1 a) + badH a) 0
        badH    = smtFunction "indH"    $ \a -> 1 + bad a
        unsafe  = smtFunction "unsafe"  $ \a -> unsafeH (getC_1 a)
        unsafeH = smtFunction "unsafeH" $ \a -> ite (isC a) (unsafe (getC_2 a)) 0
        good    = smtFunction "good"    $ \a -> ite (isC a) (1 + goodH (getC_1 a)) 0
        goodH   = smtFunction "goodH"   $ \a -> ite (isC a) (1 + good (getC_2 a)) 0

        two, twoH, count, countH :: SA -> SInteger -> SInteger
        two    = smtFunction "two"    $ \a n -> twoH a n + 1
        twoH   = smtFunction "twoH"   $ \a n -> two a n + 1
        count  = smtFunction "count"  $ \a n -> ite (n .> 0) (countH a (n - 1)) 0
        countH = smtFunction "countH" $ \a n -> ite (n .> 0) (count a (n - 1)) 0

        reject f = bounded $ expectSBVError ["Cannot determine a termination measure for mutual recursion group"] (check f)
        check f  = runSMTWith z3{extraArgs = ["-T:2", "-memory:512"]} $ do
                     a <- free_ @A
                     constrain $ f a .== (0 :: SInteger)
                     query (pure ())
        bounded action = do
          result <- Timeout.timeout 6000000 action
          result == Just () @? "Termination check timed out"

floatEquality :: TestTree
floatEquality = testGroup "nested float equality"
  [ goldenString "regress_floatEquality" $ pure $ unlines
      [ show (a, b) ++ " " ++ unwords [ row "Maybe"  (Just a) (Just b)
                                      , row "Either" (Left a :: Either Float Integer) (Left b)
                                      , row "list"   [a] [b]
                                      , row "ADT"    (BoxF (NumF a)) (BoxF (NumF b))]
      | (a, b) <- [(0, 1), (0, -0), (nan, nan), (1, 1)]]
  , testCase "literal nested fields" $ do
      forM_ [0, -0, nan, 1 :: Float] $ \a -> forM_ [0, -0, nan, 1] $ \b -> do
        let x = [Just (a, [Right a :: Either Integer Float])]
            y = [Just (b, [Right b])]
        assertEqual "literal equality" (Just (x == y)) (unliteral (literal x .== literal y))
        assertEqual "literal inequality" (Just (x /= y)) (unliteral (literal x ./= literal y))
  , testCase "Maybe" $ assertIsThm $ \(x :: SMaybe Float) y ->
      (x .== y) .== (M.isNothing x .&& M.isNothing y .|| M.isJust x .&& M.isJust y .&& M.fromJust x .== M.fromJust y)
  , testCase "Either" $ assertIsThm $ \(x :: SEither Double Integer) y ->
      (x ./= y) .== sNot (E.isLeft x .&& E.isLeft y .&& E.fromLeft x .== E.fromLeft y
                        .|| E.isRight x .&& E.isRight y .&& E.fromRight x .== E.fromRight y)
  , testCase "user type on cvc5" $ assert $ isTheoremWith cvc5 $ \(x :: SFloat) y ->
      (sBoxF (sNumF x) .== sBoxF (sNumF y)) .== (x .== y)
  , testCase "multiple fields" $ assertIsThm $ \(x :: SFloat) y i j ->
      (sWrap (M.sJust x) i .== sWrap (M.sJust y) j) .== (x .== y .&& i .== j)
  , testCase "different constructors" $ assertIsThm $ \(x :: SMaybe Float) ->
      (literal Nothing .== x) .== M.isNothing x
  , testCase "guard recursive types" $ expectSBVError ["Unsupported complicated comparison"] $
      sat $ \(x :: SBV (Branch Float)) -> x .== x
  , testCase "symbolic list requires listEq" $ expectSBVError ["listEq"] $
      sat $ \(x :: SList Float) y -> x .== y
  ]
  where row :: SymVal a => String -> a -> a -> String
        row nm a b = nm ++ " " ++ show (x .== y, x ./= y, x .=== y)
          where x = literal a
                y = literal b

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Regressions"
   [ concreteTests
   , mutualADT
   , floatEquality
   , mkCompileTest "SBVTestSuite/TestSuite/CompileTests/SCase/InfixConstructor.hs"
   , testGroup "nested ADT order"
       [ goldenString "regress_adtOrder" $ pure $ unlines
           [ show $ (literal (Just 1, 1) :: STuple (Maybe Integer) Integer) .< literal (Just 2, 1)
           , show $ (literal [Nothing, Just 1] :: SList (Maybe Integer)) .< literal [Nothing, Just 2]
           , show $ (literal [Right 3] :: SList (Either Bool Integer)) .< literal [Left True]
           , show $ (literal (High, 0) :: STuple Priority Integer) .<= literal (Medium, 1)
           ]
       , testCase "Maybe and Either" $ assertIsThm $ \(x :: STuple (Maybe Integer) (Either Integer Word8)) y ->
           let (a, b) = untuple x
               (c, d) = untuple y
           in (x .< y) .== (a .< c .|| (a .== c .&& b .< d))
       , testCase "enum" $ assertIsThm $ \(x :: STuple Priority Integer) y ->
           let (a, b) = untuple x
               (c, d) = untuple y
           in (x .>= y) .== (a .> c .|| (a .== c .&& b .>= d))
       , testCase "nested constructors on cvc5" $ assert $ isTheoremWith cvc5 $ \(x :: STuple Integer (Maybe (Either Integer Word8))) y ->
           let (a, b) = untuple x
               (c, d) = untuple y
           in (x .< y) .== (a .< c .|| (a .== c .&& b .< d))
       , testCase "unsupported field" $ expectSBVError ["Cannot order", "Letter"] $
           sat $ \(x :: STuple Letter Integer) y -> x .< y
       ]
   , goldenString "regress_bmcDeadEnd" $ do
       let step (x :: SInteger) y = x .< 1 .&& y .== x + 1
           search bound = do
             cover  <- bmcCover  bound False (pure ()) (.== 0) step (.== 2)
             refute <- bmcRefute bound False (pure ()) (.== 0) step (./= 2)
             pure [cover, refute]
       r <- Timeout.timeout 3000000 $ mapM search [Just 6, Nothing]
       case r of
         Nothing -> assertFailure "BMC continued after all paths ended"
         Just rs -> pure $ unlines (map show (concat rs))
   , testCase "float set predicates" $ do
       assertIsThm $ \(s :: SSet Float) ->
         S.isEmpty s .== S.isSubsetOf s S.empty .&& S.isFull s .== S.isSubsetOf S.full s
       assertIsThm $ \(s :: SSet Double) ->
         S.disjoint s (S.singleton 1) .== S.notMember 1 s
       assertIsThm $ \(s :: SSet Float) ->
         S.isProperSubsetOf s (S.insert (-0) s) .== S.notMember 0 s
   , testCase "distinct on float tuples" $ do
       let check a b c = assertIsThm $ \(x :: STuple Float Integer) y z ->
             x .=== literal (a, 1) .&& y .=== literal (b, 1) .&& z .=== literal (3, 1)
             .=> (distinct [x, y, z] .== literal c)
       check nan nan True
       check 0 (-0) False
   , testCase "distinct on float ADTs" $
       assertIsThm $ \(x :: SFloat) -> distinct [M.sJust x, M.sJust (-0)] .== (x ./= 0)
   , goldenString "regress_bmcInitial" $ do
       let impossible (x :: SInteger) = x .> 3 .&& x .< 1
           -- Fail immediately if the unbounded search tries to extend an empty path.
           noStep _ _ = error "BMC took a step from an impossible initial state"
           next x y   = y .== x + (1 :: SInteger)
       cover  <- bmcCover  Nothing False (pure ()) impossible noStep (.== 2)
       refute <- bmcRefute Nothing False (pure ()) impossible noStep (./= 2)
       path   <- bmcCover (Just 3) False (pure ()) (.== 0) next (.== 2)
       pure $ unlines (map show [cover, refute, path])
   , testCase "smin and smax on Haskell lists" $ do
       let x = uninterpret "x" :: SInteger
           y = uninterpret "y" :: SInteger
       forM_ [smin, smax] $ \pick -> do
         expectSBVError ["Cannot merge instances of lists", "same length"] $
           evaluate (pick [x] [y, 0])
         assertEqual "equal lengths" 1 (length (pick [x] [y]))
       assertEqual "known minimum" 1 (length (smin [0] [1, x]))
       assertEqual "known maximum" 2 (length (smax [0] [1, y]))
     -- A backslash in a string is a character like any other, it does not start an escape sequence
   , run "regress_strBackslash"   $ show <$> proveWith z3 (\(s :: SString) -> s .== literal "\\u{41}" .=> s .== literal "A")
   , run "regress_regexBackslash" $ show <$> satWith   z3 (\(s :: SString) -> s `R.match` R.Literal "\\u{41}" .&& L.length s .== 1)

     -- A character has a non-negative code, even after the assertions are reset
   , run "regress_charAfterReset" $ fmap show $ runSMTWith z3 $ query $ do
                                          c :: SChar <- freshVar_
                                          constrain $ C.ord c .< 0
                                          before <- checkSat
                                          resetAssertions
                                          constrain $ C.ord c .< 0
                                          after <- checkSat
                                          pure (before, after)

     -- Same, for a character created in an assertion frame that gets popped
   , run "regress_charAfterPop"   $ fmap show $ runSMTWith z3 $ query $ do
                                          push 1
                                          c :: SChar <- freshVar_
                                          pop 1
                                          constrain $ C.ord c .< 0
                                          checkSat

     -- The universal set of characters, and the complement of a set of rationals
   , testCase "regress_setFullChar" $ assertIsSat $ \(s :: SSet Char) -> S.isFull s
   , run "regress_setComplRat"    $ show <$> proveWith z3 (\(s :: SSet Rational) t -> t ./= S.complement s)

     -- A set whose elements contain a character. The implied nonemptiness
     -- helps Z3 5.5.0 find a model without fixing the character.
   , run "regress_setTupleChar"   $ show <$> satWith z3 (\(s :: SSet (Char, Bool)) x ->
                                        x `S.member` s .&& L.singleton (x^._1) ./= literal "")

   , testGroup "regress_stored"
       [ testCase (show k) $ needsValidity k == expected @? show k
       | (k, expected) <- [ (kindOf (Proxy @(Loop Char)),               False)
                          , (kindOf (Proxy @(Pass Char)),               False)
                          , (kindOf (Proxy @(Keep Char)),               False)
                          , (kindOf (Proxy @(Store Char)),              False)
                          , (kindOf (Proxy @(Loop Rational)),           False)
                          , (kindOf (Proxy @(Pass Rational)),           False)
                          , (kindOf (Proxy @(Keep Rational)),           True)
                          , (kindOf (Proxy @(Store Rational)),          True)
                          , (kindOf (Proxy @(Keep Integer)),            False)
                          , (kindOf (Proxy @(Wrap9 Char)),              False)
                          , (kindOf (Proxy @(Wrap9 Rational)),          True)
                          , (kindOf (Proxy @(Stable Char Int8 Bool)),   False)
                          , (kindOf (Proxy @(Stable Rational Int8 Bool)), True)
                          , (kindOf (Proxy @(Grow Bool)),               True)
                          , (kindOf (Proxy @(Outer Bool)),              True)
                          , (kindOf (Proxy @(Inner Bool)),              True)
                          , (kindOf (Proxy @(Mixed Char)),              False)
                          , (kindOf (Proxy @(Mixed String)),            False)
                          , (kindOf (Proxy @(Mixed Rational)),          True)
                          , (kindOf (Proxy @Packet),                    False)
                          , (kindOf (Proxy @Collection),                True)
                          , (kindOf (Proxy @BoxF),                      False)
                          , (kindOf (Proxy @Invoice),                   True)
                          , (KChar,                                     False)
                          , (KRational,                                 True)
                          , (KArray KChar KBool,                        False)
                          , (KArray KRational KBool,                    False)
                          , (KArray KBool KChar,                        False)
                          , (KArray KBool KRational,                    True)
                          ]]
   , testGroup "regress_recursiveValidity"
       [ testCase "tree" $ checkUnsat z3 $ badTr <$> free_
       , testCase "treeCVC5" $ expectCharRejection $ satWith cvc5 badTr
       , testCase "treeRational" $ checkUnsat z3 $ badBranch <$> free_
       , testCase "treeRationalCVC5" $ checkUnsat cvc5 $ badBranch <$> free_
       , testCase "valid" $ assertIsSat $ \x -> x .== sTrF (sTrL (literal 'a')) (sTrL (literal 'b'))
       , testCase "mutual" $ checkUnsat z3 $ do
            x <- free_
            pure $ isOddNode x .&& x ./= sOddNode (getOddNode_1 x)
       , testCase "container" $ checkUnsat z3 $ do
            x :: SBV (Grove Char) <- free_
            pure $ isGrove x .&& x ./= sGrove (getGrove_1 x) (getGrove_2 x)
       , testCase "containerFloatSet" $ checkUnsat z3 $ do
            x :: SBV (Grove (RCSet Float)) <- free_
            pure $ isGrove x .&& x ./== sGrove (getGrove_1 x) (getGrove_2 x)
         -- Z3 and cvc5 reject this datatype itself as not well-founded.
       , testCase "rose" $ do
            smt <- generateSMTBenchmarkSat (\(x :: SBV Rose) -> x .== x)
            assert $ "(define-fun-rec |sbv.valid." `isInfixOf` smt && "(seq.nth (getRose_2 " `isInfixOf` smt
       , testCase "function" $ checkUnsat z3 $ do
            i :: SInteger <- free_
            pure $ badBranch (uninterpret "tree" i)
       , testCase "accessor" $ checkUnsat z3 $ pure $ badBranch (M.fromJust M.sNothing)
       , testCase "index" $ checkUnsat z3 $ pure $ badBranch (L.elemAt (literal []) 0)
       , testCase "query" $ do
            r <- runSMTWith z3 $ do
                    setTimeOut 5000
                    query $ do
                      constrain $ quantifiedBool $ \(Exists x) -> badBranch x
                      checkSat
            r `showsAs` "Unsat"
       , testCase "instances" $ do
            r <- runSMTWith z3 $ do
                    setTimeOut 5000
                    x :: SBV (Branch String) <- free_
                    constrain $ x .== sTip (literal "abc")
                    query $ do
                      a <- checkSat
                      push 1
                      y :: SBV (Branch Rational) <- freshVar_
                      let bad = badBranch y
                      constrain bad
                      b <- checkSat
                      pop 1
                      constrain bad
                      c <- checkSat
                      resetAssertions
                      constrain bad
                      d <- checkSat
                      pure (a, b, c, d)
            r `showsAs` "(Sat,Unsat,Unsat,Unsat)"
       , testCase "rational" $ do
            smt <- generateSMTBenchmarkSat (\(x :: SBV (Branch Rational)) -> x .== x)
            assert $ "(define-fun-rec |sbv.valid." `isInfixOf` smt && "(sbv.rat.isRational (getTip_1 " `isInfixOf` smt
       , testCase "floatSet" $ checkUnsat z3 $ do
            x :: SBV (Branch (RCSet Float)) <- free_
            pure $ isSplit x .&& x ./== sSplit (getSplit_1 x) (getSplit_2 x)
       , testCase "unrestricted" $ do
            smt <- generateSMTBenchmarkSat (\(x :: SBV (Branch Integer, Loop Char, Keep Integer)) -> x .== x)
            assert $ not $ "sbv.valid." `isInfixOf` smt
       , testCase "nestedGrowingFallback" $ checkUnsat z3 $ do
            a :: SArray Integer (Rational, Nest (Nest Bool)) <- free_
            pure $ readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0
       , testCase "sameSort" $ do
            smt <- generateSMTBenchmarkSat (\(x :: SBV (Branch (Rational, AlgReal), Branch (AlgReal, Rational))) -> x .== x)
            assert $ length (filter ("(define-fun-rec |sbv.valid." `isPrefixOf`) (lines smt)) == 2
       , testCase "growing" $ rejects "growing" $ runSMTWith z3 $ registerType (Proxy @(Keep Rational))
       , testCase "growingField" $ rejects "growing" $ runSMTWith z3 $ registerType (Proxy @(Store Rational))
       ]
   , testCase "regress_missingADT" $ rejects "MissingADT" $ evaluate $ needsValidity (KApp "MissingADT" [])
   , testCase "regress_storedSetParameter" $ do
         let bag k = KADT "Bag" [("a", k)] [("Bag", [KSet (KVar "a")])]
         assert $ map (needsValidity . bag) [KFloat, KBool, KChar, KString, KRational] == [True, False, False, False, True]
   , testCase "regress_boxEq" $ assertIsThm $ \x -> x .== 0 .=> sBoxF (sNumF x) .== sBoxF (sNumF (-0))
   , testCase "regress_boxElem" $ assertIsThm $ \x -> x .== 0 .=> sBoxF (sNumF x) `L.elem` L.singleton (sBoxF (sNumF (-0)))
   , testCase "regress_boxAllSat" $ do
         let choices x = sOr [x .=== sBoxF (sNumF v) | v <- [0, -0, nan]]
         fast <- numberOfModels choices
         slow <- numberOfModels $ \x -> choices x .&& quantifiedBool (\(Exists (i :: SInteger)) -> i .== 0)
         (fast, slow) `showsAs` "(3,3)"
   , testCase "regress_packetFull" $ assertIsSat $ \(s :: SSet Packet) -> s .== S.full
   , testCase "regress_packetComplement" $ assertIsSat $ \(s :: SSet Packet) -> S.complement s .== S.empty
   , testCase "regress_invoiceFull" $ rejects "The universal set" $
         satWith z3 $ \(s :: SSet Invoice) -> s .== S.full
   , testCase "regress_invoiceComplement" $ rejects "Set.complement is not available" $
         satWith z3 $ \(s :: SSet Invoice) -> S.complement s .== S.empty
   , testCase "regress_packet" $ do
         checkUnsat z3 $ badPacket <$> free_
         assertIsSat $ \x -> x .== sPacket (sLetter (literal 'z'))
   , testCase "regress_packetCVC5" $ expectCharRejection $ satWith cvc5 badPacket
   , testCase "regress_packetMixedCVC5" $ expectCharRejection $ satWith cvc5 (badMixed @Char)
   , testGroup "regress_packetRational"
       [ testGroup nm
          [ testCase "packet" $ checkUnsat cfg $ badInvoice <$> free_
          , testCase "mixed" $ checkUnsat cfg $ badMixed @Rational <$> free_
          ] | (nm, cfg) <- [("Z3", z3), ("cvc5", cvc5)]]
   , testCase "regress_packetMixed" $ do
         checkUnsat z3 $ badMixed @Char <$> free_
         assertIsSat   $ \(x :: SBV (Mixed Char)) -> isMissing x
         assertIsSat   $ \(x :: SBV (Mixed String)) -> x .== sMixed (sWrap 1 9) (sWrap (sWrap "abc" 0) 0)
   , testCase "regress_packetList" $
         assertIsntSat $ \xs -> L.length xs .== 1 .&& xs ./= L.singleton (sPacket (getPacket_1 (L.elemAt xs 0)))
   , testCase "regress_packetArray" $
         assertIsntSat $ \(a :: SArray Integer Packet) -> badPacket (readArray a 0)
   , testCase "regress_packetSet" $
         assertIsntSat $ \(s :: SSet Packet) -> s ./= S.empty .&& quantifiedBool (\(Forall x) -> x `S.notMember` s)
   , testCase "regress_packetQuery" $ do
         r <- runSMTWith z3 $ query $ do
                 constrain $ quantifiedBool $ \(Exists x) -> badPacket x
                 checkSat
         r `showsAs` "Unsat"
   , testCase "regress_packetAccessor" $
         assertIsntSat $ badPacket $ M.fromJust M.sNothing
   , testCase "regress_packetIndex" $
         assertIsntSat $ badPacket $ L.elemAt (literal []) 0
   , testCase "regress_packetUF" $
         assertIsntSat $ \(i :: SInteger) -> badPacket (uninterpret "packet" i)
   , testCase "regress_loopArray" $
         assertIsntSat $ \(a :: SArray Integer (Char, Loop Bool)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0
   , testCase "regress_nestedFloatSet" $
         assertIsntSat $ \x -> x ./== sCollection (getCollection_1 x)
   , testCase "regress_nestedRational" $ do
         smt <- generateSMTBenchmarkSat (\(x :: SBV Invoice) -> x .== x)
         assert $ "(sbv.rat.isRational (getFraction_1 (getInvoice_1 " `isInfixOf` smt

     -- Indexing a string out of bounds is some character, which has a non-negative code
   , run "regress_strAtBounds"    $ show <$> satWith   z3 (\(s :: SString) -> s .== "" .&& C.ord (s `L.elemAt` 0) .< 0)

     -- Rotating by a negative amount rotates in the other direction. The expected values are 128, 128, 2, and 2147483648, twice each.
   , run "regress_rotateNegative" $ do
          let i8 = -1 :: SInt8
              i4 = -1 :: SInt 4
          s1 <- valueOf $ \r -> r .== sRotateLeft  (1 :: SWord8)   (uninterpret "i8" :: SInt8)  .&& uninterpret "i8" .== i8
          s2 <- valueOf $ \r -> r .== sRotateLeft  (1 :: SWord 32) (uninterpret "i4" :: SInt 4) .&& uninterpret "i4" .== i4
          pure $ unlines [ show (sRotateLeft  (1 :: SWord8)   i8)
                         , s1
                         , show (sRotateRight (1 :: SWord8)   i8)
                         , show (sRotateLeft  (1 :: SWord 32) i4)
                         , s2
                         ]

     -- Barrel rotation, where the rotation amount is too narrow to hold the size of the rotated value. Expected: 2, twice.
   , run "regress_rotateBarrel"   $ do
          s <- valueOf $ \r -> r .== sBarrelRotateLeft (1 :: SWord 5) (uninterpret "c" :: SWord 2) .&& uninterpret "c" .== (1 :: SWord 2)
          pure $ unlines [show (sBarrelRotateLeft (1 :: SWord 5) (1 :: SWord 2)), s]

     -- Concrete arithmetic on sized integers stays in range, and agrees with the symbolic versions
   , run "regress_intNQuotRem"    $ pure $ show ( (minBound :: IntN 8) `quotRem` (-1)
                                                , (minBound :: IntN 8) `divMod`  (-1)
                                                , (minBound :: SInt 8) `sQuotRem` (-1)
                                                )
   , run "regress_intNPopCount"   $ pure $ show (popCount (-1 :: IntN 8), popCount (minBound :: IntN 8), sPopCount (-1 :: SInt 8))

     -- An inner timeout must not cancel the outer one. We look at the time-out each check is sent with:
     -- The outer value, the inner value, and the outer value again.
   , run "regress_nestedTimeout"  $ withSystemTempDirectory "sbvNestedTimeout" $ \d -> do
          let f = d </> "transcript.smt2"
          _  <- runSMTWith z3{transcript = Just f} $ query $ timeout 1000000 $ do a <- checkSat
                                                                                  b <- timeout 2000000 checkSat
                                                                                  c <- checkSat
                                                                                  pure (a, b, c)
          ls <- lines <$> readFile f
          pure $ unlines [drop 2 (dropWhile (/= ']') h) | (h, l) <- zip ls (drop 1 ls), l == "(check-sat)"]

     -- The result must carry the configuration of the solver that was actually used, not the default one
   , run "regress_maxBVConfig"    $ do SatResult r <- runSMTWith z3{printBase = 16} $ do x <- sWord8 "x"
                                                                                         constrain $ x .< 5
                                                                                         maxBV False x
                                       pure $ case r of
                                                Satisfiable cfg _ -> "printBase = " ++ show (printBase cfg) ++ "\n" ++ show (SatResult r)
                                                _                 -> "Unexpected: " ++ show (SatResult r)

     -- Rounding to milliseconds carries into the seconds
   , run "regress_showTDiff"      $ pure $ show (map showTDiff [0.9999, 59.9999, 0.0004, 3599.9996, 1.5])

     -- The assertions that define a value must survive a pop and a reset. Each of these is unsatisfiable, before and after.
   , stack "regress_stackRational" $ do q :: SRational <- freshVar_
                                        pure $ q .== 1 .&& sRealToSRational (sRationalToSReal q) ./= q
   , stack "regress_stackSome"     $ pure $ some "regressOne" (.== (1 :: SInteger)) ./= 1
   , stack "regress_stackFloat"    $ do f :: SFloat <- freshVar_
                                        pure $ f .== 1 .&& sFloatAsSWord32 f ./= 0x3f800000

     -- Same for a transitive closure. The solver cannot decide much about these, so we look at what is asserted after the
     -- pop and the reset instead: Both the definition of the closure, and of the relation it is the closure of.
   , run "regress_stackClosure" $ withSystemTempDirectory "sbvStackClosure" $ \d -> do
          let f = d </> "transcript.smt2"
              mk :: Query SBool
              mk = do a :: SInteger <- freshVar_
                      b :: SInteger <- freshVar_
                      pure $ mkTransitiveClosure "regressLess" (uncurry (.<)) (a, b)
          _  <- runSMTWith z3{transcript = Just f} $ query $ do push 1
                                                                c <- mk
                                                                constrain c
                                                                pop 1
                                                                io $ appendFile f "; after the pop\n"
                                                                resetAssertions
          ls <- lines <$> readFile f
          let asserts = filter ("(assert" `isPrefixOf`)
              afterPop   = asserts $ takeWhile (/= "(reset-assertions)") $ dropWhile (/= "(pop 1)") ls
              afterReset = asserts $ dropWhile (/= "(reset-assertions)") ls
          pure $ unlines $ ["pop:"] ++ afterPop ++ ["reset:"] ++ afterReset

     -- An unspecified value is still a value of its type: Indexing out of bounds, and accessors on the wrong constructor
   , run "regress_nthTupleChar"   $ show <$> satWith z3 (C.ord (L.elemAt (literal [] :: SList (Char, Bool)) 0 ^. _1) .< 0)
   , run "regress_justChar"       $ show <$> satWith z3 (C.ord (M.fromJust  (literal Nothing    :: SMaybe Char))            .< 0)
   , run "regress_leftChar"       $ show <$> satWith z3 (C.ord (E.fromLeft  (literal (Right 1)  :: SEither Char Integer))   .< 0)
   , run "regress_rightChar"      $ show <$> satWith z3 (C.ord (E.fromRight (literal (Left  1)  :: SEither Integer Char))   .< 0)

     -- And where they are specified, we must get what was put in
   , run "regress_nthDefined"     $ show <$> satWith z3 (\n -> L.elemAt (L.singleton (E.sRight n :: SEither Char Integer)) 0 ./= E.sRight n)
   , run "regress_accDefined"     $ show <$> satWith z3 (\c -> E.fromLeft (E.sLeft c :: SEither Char Integer) ./= c)
   , testGroup "regress_accArrayVariants"
       [ accessors "plain"     (Proxy @Char)             (Proxy @Rational)
       , accessors "tag"       (Proxy @(Tag Char))       (Proxy @(Tag Rational))
       , accessors "wrap"      (Proxy @(Wrap (Wrap Char))) (Proxy @(Wrap (Wrap Rational)))
       , accessors "deep"      (Proxy @(Wrap9 Char))     (Proxy @(Wrap9 Rational))
       , accessors "short"     (Proxy @(ShortFirst Char)) (Proxy @(ShortFirst Rational))
       , accessors "parameter" (Proxy @(Param Char Bool)) (Proxy @(Param Rational Bool))
       , testCase "stable Char cvc5" $ expectCharRejection $ satWith cvc5 (badAccess (Proxy @(St9 Char Bool)))
       , testCase "tag2" $ checkUnsat z3 $ badAccess (Proxy @(Tag2 Rational)) <$> free_
       , testCase "tag9" $ checkUnsat z3 $ badAccess (Proxy @(Tag9 Rational)) <$> free_
       , testCase "long" $ checkUnsat z3 $ badAccess (Proxy @(LongFirst Rational)) <$> free_
       , testCase "integer" $ checkUnsat z3 $ badAccess (Proxy @(Param Rational Integer)) <$> free_
       , testCase "recursive" $ checkUnsat z3 $ badAccess (Proxy @(Branch Rational)) <$> free_
       , testCase "recursive cvc5" $ checkUnsat cvc5 $ badAccess (Proxy @(Branch Rational)) <$> free_
       ]
   , run "regress_accArray"       $ show <$> satWith z3 (badAccess (Proxy @Char))
   , run "regress_accArrayCVC5"   $ show <$> satWith cvc5 (badAccess (Proxy @Rational))
   , run "regress_accArrayTag"    $ do r1 <- satWith z3   (badAccess (Proxy @(Tag Char)))
                                       r2 <- satWith z3   (\(i :: SInteger) -> C.ord (getTag_1 (readArray (M.fromJust (M.sNothing :: SMaybe (ArrayModel Integer (Tag Char)))) i)) .< 0)
                                       r3 <- satWith z3   (\(l :: SList (ArrayModel Integer (Tag Char))) -> L.length l .== 1 .&& readArray (l `L.elemAt` 0) 0 ./= readArray (L.head l) 0)
                                       r4 <- satWith cvc5 (badAccess (Proxy @(Tag Rational)))
                                       pure $ show (r1, r2, r3, r4)
   , run "regress_accArrayWrap"   $ do r1 <- satWith z3   (badAccess (Proxy @(Wrap (Wrap Char))))
                                       r2 <- satWith cvc5 (badAccess (Proxy @(Wrap (Wrap Rational))))
                                       r3 <- satWith z3   (badAccess (Proxy @(Tag2 Char)))
                                       r4 <- satWith z3   (\(i :: SInteger) -> C.ord (getTag2_1 (readArray (M.fromJust (M.sNothing :: SMaybe (ArrayModel Integer (Tag2 Char)))) i)) .< 0)
                                       pure $ show (r1, r2, r3, r4)
   , run "regress_accArrayDeep"   $ do r1 <- satWith z3   (badAccess (Proxy @(Wrap9 Char)))
                                       r2 <- satWith cvc5 (badAccess (Proxy @(Wrap9 Rational)))
                                       r3 <- satWith z3   (badAccess (Proxy @(Tag9 Char)))
                                       pure $ show (r1, r2, r3)
   , run "regress_accArrayOrder"  $ do r1 <- satWith z3   (badAccess (Proxy @(ShortFirst Char)))
                                       r2 <- satWith z3   (badAccess (Proxy @(LongFirst Char)))
                                       r3 <- satWith z3   (badAccess (Proxy @(Param Char Bool)))
                                       r4 <- satWith z3   (badAccess (Proxy @(Param Char Integer)))
                                       r5 <- satWith cvc5 (badAccess (Proxy @(ShortFirst Rational)))
                                       r6 <- satWith cvc5 (badAccess (Proxy @(Param Rational Bool)))
                                       pure $ show (r1, r2, r3, r4, r5, r6)
   , run "regress_accArrayGrow"   $ show <$> satWith z3 (badAccess (Proxy @(Grow Bool)))
     -- Stable changes its last parameter on recursion. cvc5 1.5 rejects
     -- this non-regular datatype, so check both instantiations with Z3.
   , run "regress_accArrayStable" $ do r1 <- satWith z3 (badAccess (Proxy @(St9 Char Bool)))
                                       r2 <- satWith z3 (badAccess (Proxy @(St9 Rational Bool)))
                                       pure $ show (r1, r2)
   , run "regress_accArrayMutual" $ show <$> satWith z3 (badAccess (Proxy @(Outer9 Bool)))
   , testCase "regress_accArrayInner" $ rejects "growing" $
         satWith z3 (badAccess (Proxy @(Inner Bool)))
   , run "regress_accArrayRec"    $ do r1 <- satWith z3   (badAccess (Proxy @Tr))
                                       r2 <- satWith z3   (\(i :: SInteger) -> let t = readArray (M.fromJust (M.sNothing :: SMaybe (ArrayModel Integer Tr))) i
                                                                               in isTrL t .&& C.ord (getTrL_1 t) .< 0)
                                       pure $ show (r1, r2)
   , run "regress_nthTag"         $ show <$> satWith z3 (\(x :: SBV (Tag Char)) -> L.elemAt (L.singleton x) 0 ./= x)
   , run "regress_nthTagChar"     $ show <$> satWith z3 (C.ord (getTag_1 (L.elemAt (literal [] :: SList (Tag Char)) 0)) .< 0)

     -- The names SBV generates for bound variables must not clash with user given names
   , run "regress_binderSet"      $ show <$> satWith z3 (S.isEmpty (uninterpret "set0" :: SSet (Char, Bool)))
   , run "regress_binderSeq"      $ show <$> satWith z3 (L.length (uninterpret "seq0" :: SList (Char, Bool)) .== 0)
   , run "regress_binderArg"      $ show <$> satWith z3 ((uninterpret "a1" :: SInteger -> SChar) 0 .== literal 'a')
   , run "regress_binderClosure"  $ show <$> satWith z3 (\(a :: SBool) b -> sNot (mkTransitiveClosure "x" (const sFalse) (a, b)))

     -- An exception must not leave the inner time-out in effect: The values are the outer, the inner, and the outer again.
   , run "regress_timeoutExcept"  $ withSystemTempDirectory "sbvTimeoutExcept" $ \d -> do
          let f = d </> "transcript.smt2"
          _  <- runSMTWith z3{transcript = Just f} $ query $ timeout 1000000 $ do a <- checkSat
                                                                                  b <- timeout 2000000 (checkSat >>= \r -> io (ioError (userError "bail out")) >> pure r)
                                                                                         `catchError` (\_ -> pure Unk)
                                                                                  c <- checkSat
                                                                                  pure (a, b, c)
          ls <- lines <$> readFile f
          pure $ unlines [drop 2 (dropWhile (/= ']') h) | (h, l) <- zip ls (drop 1 ls), l == "(check-sat)"]

     -- Character set complements work both concretely and symbolically.
   , run "regress_complConcrete"  $ pure $ show (literal 'a' `S.member` S.complement (S.empty :: SSet Char))
   , testCase "regress_complLiteral" $ assertIsSat $ \(s :: SSet Char) -> s .== S.complement S.empty
   , testCase "regress_complSymbolic" $ assertIsntSat $ \(s :: SSet Char) -> s .== S.complement s
   , run "regress_complTuple"     $ pure $ show ( S.complement (S.empty :: SSet (Char, AlgReal))
                                                , S.complement (S.full  :: SSet (Rational, Float))
                                                )
   , run "regress_complMember"    $ pure $ show ( unliteral $ literal ('x', 1) `S.member` S.complement (S.empty :: SSet (Char, AlgReal))
                                                , unliteral $ literal (1, 2)   `S.member` S.complement (S.full  :: SSet (Rational, Float))
                                                )
   , run "regress_complEmptyFull" $ pure $ show ( unliteral $ S.isEmpty (S.complement (S.empty :: SSet Char))
                                                , unliteral $ S.isFull  (S.complement (S.full  :: SSet Rational))
                                                , unliteral $ S.isFull  (S.complement (S.empty :: SSet (Char, AlgReal)))
                                                , unliteral $ S.isEmpty (S.complement (S.full  :: SSet (Rational, Float)))
                                                )
   , run "regress_setEmptyFull"   $ pure $ let e = S.empty :: SSet (Char, AlgReal)
                                               u = S.full  :: SSet (Char, AlgReal)
                                           in show ( (e `S.union` u, u `S.intersection` e, u `S.difference` u, e `S.difference` u)
                                                   , (unliteral (e `S.isSubsetOf` u), unliteral (u `S.isSubsetOf` u), unliteral (e `S.disjoint` u))
                                                   , (unliteral (e `S.isProperSubsetOf` u), unliteral (u `S.isProperSubsetOf` u), unliteral (e `S.isProperSubsetOf` e))
                                                   , (literal ('a', 1) `S.insert` u, literal ('a', 1) `S.delete` e)
                                                   )
   , run "regress_setSubsetRev"   $ pure $ let e = S.empty :: SSet (Char, AlgReal)
                                               u = S.full  :: SSet (Char, AlgReal)
                                               x = literal ('a', 1)
                                           in show ( ( unliteral ((S.full :: SSet Char)              `S.isSubsetOf` S.empty)
                                                     , unliteral ((S.full :: SSet Rational)          `S.isSubsetOf` S.empty)
                                                     , unliteral (u                                  `S.isSubsetOf` e)
                                                     , unliteral ((S.full :: SSet (Rational, Float)) `S.isSubsetOf` S.empty)
                                                     )
                                                   , (unliteral (e `S.isSubsetOf` e), unliteral (u `S.isSubsetOf` u))
                                                   , (unliteral ((x `S.insert` e) `S.isSubsetOf` e), unliteral (u `S.isSubsetOf` (x `S.delete` u)))
                                                   )
   , run "regress_setSubsetFloat" $ do r1 <- proveWith z3 $ \(s :: SSet Float) -> S.isSubsetOf s S.empty .=> S.notMember 1 s
                                       r2 <- proveWith z3 $ \(s :: SSet Float) -> S.isSubsetOf S.full s  .=> S.member    1 s
                                       r3 <- proveWith z3 $ sNot $ S.isSubsetOf S.full (S.singleton 1 :: SSet Float)
                                       r4 <- proveWith z3 $ sNot $ S.isSubsetOf (1 `S.delete` S.full) (S.empty :: SSet Float)
                                       r5 <- proveWith z3 $ \(s :: SSet Double) -> S.isSubsetOf s S.empty .=> S.notMember 1 s
                                       r6 <- proveWith z3 $ \(s :: SSet FPHalf) -> S.isSubsetOf s S.empty .=> S.notMember 1 s
                                       pure $ show (r1, r2, r3, r4, r5, r6)
   , run "regress_setFloatZeros"  $ do r1 <- proveWith z3 $ S.member (-0) (S.insert 0 (S.empty :: SSet Float))
                                       r2 <- proveWith z3 $ \(s :: SSet Float) -> S.member 0 s .== S.member (-0) s
                                       r3 <- proveWith z3 $ \(x :: SFloat) y s -> x .== y .=> S.member x s .== S.member y s
                                       r4 <- proveWith z3 $ \(s :: SSet Double) -> S.notMember 0 (S.delete (-0) s)
                                       r5 <- proveWith z3 $ \(s :: SSet FPHalf) -> S.member (-0) (S.insert 0 s)
                                       pure $ show (r1, r2, r3, r4, r5)
   , run "regress_setFloatNaN"    $ do r1 <- proveWith z3 $ sNot $ S.member nan (S.insert nan (S.empty :: SSet Float))
                                       r2 <- proveWith z3 $ \(x :: SFloat) s -> S.member x (S.insert x s) .== sNot (fpIsNaN x)
                                       r3 <- proveWith z3 $ \(y :: SFloat) s -> S.member y (S.insert nan s) .== S.member y s
                                       r4 <- proveWith z3 $ \(y :: SDouble) s -> S.member y (S.delete nan s) .== S.member y s
                                       r5 <- proveWith z3 $ \(x :: SFPHalf) s -> fpIsNaN x .=> S.notMember x s
                                       pure $ show (r1, r2, r3, r4, r5)
   , run "regress_setFloatFull"   $ do r1 <- proveWith z3 $ \(x :: SFloat) -> S.member x S.full .== sNot (fpIsNaN x)
                                       r2 <- proveWith z3 $ \(x :: SFloat) s -> S.member x (S.complement s) .== (sNot (fpIsNaN x) .&& S.notMember x s)
                                       r3 <- proveWith z3 $ \(s :: SSet Float) -> let t = S.complement (S.complement s) in s `S.isSubsetOf` t .&& t `S.isSubsetOf` s
                                       r4 <- proveWith z3 $ \(s :: SSet Double) -> S.full `S.isSubsetOf` (s `S.union` S.complement s)
                                       r5 <- proveWith z3 $ \(s :: SSet Float) -> S.isSubsetOf S.full s .=> S.member (-0) s
                                       pure $ show (r1, r2, r3, r4, r5)
   , run "regress_setFloatConst"  $ pure $ show ( S.fromList [0, -0, 0/0, 1 :: Float]
                                                , (-0) `S.insert` S.singleton (0 :: SFloat)
                                                , S.complement (S.fromList [-0 :: Double])
                                                , ( unliteral (S.member (-0) (S.fromList [0 :: Float]))
                                                  , unliteral (S.member nan (nan `S.insert` (S.empty :: SSet Float)))
                                                  , unliteral (S.member 0 ((-0) `S.delete` S.fromList [0, 1 :: Float]))
                                                  , unliteral (S.fromList [0 :: Float] `S.isSubsetOf` S.fromList [-0, 2])
                                                  )
                                                )
   , run "regress_setCharModel"   $ do r1 <- satWith z3 (\(s :: SSet (Char, Bool)) -> S.member (literal ('a', True)) s)
                                       r2 <- satWith z3 (\(s :: SSet (Char, Bool)) -> S.notMember (literal ('a', True)) s .&& S.member (literal ('b', False)) s)
                                       r3 <- satWith z3 (\(s :: SSet (Maybe Char)) -> S.member (M.sJust (literal 'a')) s .&& S.member M.sNothing s)
                                       r4 <- satWith z3{validateModel = True} (\(s :: SSet (Char, Bool)) -> S.member (literal ('a', True)) s)
                                       pure $ show (r1, r2, r3, r4)
   , run "regress_ratAfterReal"   $ do r1 <- satWith z3 (\(x :: SReal) (s :: SSet (Char, Rational)) -> x .== 1 .&& s .== S.fromList [('a', 1 % 3)])
                                       r2 <- satWith z3 (\(s :: SSet (Char, Rational)) (x :: SReal) -> x .== 1 .&& s .== S.fromList [('a', 1 % 3)])
                                       r3 <- satWith z3 (\(x :: SReal) (q :: SRational) -> x .== 1 .&& q .== literal (1 % 3))
                                       r4 <- satWith z3 (\(x :: SReal) (s :: SSet Rational) -> x * x .== 2 .&& s .== S.fromList [1 % 3, 2 % 7])
                                       pure $ show (r1, r2, r3, r4)
   , run "regress_setFloatModel"  $ show <$> satWith z3 (\(s :: SSet Float) -> S.member (-0) s .&& S.notMember 1 s .&& S.member 2 s)
   , run "regress_setFloatNested" $ show <$> proveWith z3 (\(s :: SSet (Integer, Float)) -> S.member (literal (1, 1)) (S.insert (literal (1, 1)) s))
   , run "regress_setFloatADT"    $ show <$> satWith z3 (\(s :: SSet NumF) -> S.member (sNumF 0) s .&& S.notMember (sNumF (-0)) s)
   , run "regress_setFloatADTADT" $ show <$> satWith z3 (\(s :: SSet BoxF) -> S.member (sBoxF (sNumF 0)) s .&& S.notMember (sBoxF (sNumF (-0))) s)
   ]

-- | Check a condition in a query, remove it by a pop or by a reset, and check it again. The condition is built
-- inside the frame, so whatever it needs is declared and defined there.
stack :: TestName -> Query SBool -> TestTree
stack nm mk = run nm $ do
   viaPop   <- runSMTWith z3 $ query $ do push 1
                                          c <- mk
                                          constrain c
                                          r1 <- checkSat
                                          pop 1
                                          constrain c
                                          r2 <- checkSat
                                          pure (r1, r2)
   viaReset <- runSMTWith z3 $ query $ do c <- mk
                                          constrain c
                                          r1 <- checkSat
                                          resetAssertions
                                          constrain c
                                          r2 <- checkSat
                                          pure (r1, r2)
   pure $ "pop:   " ++ show viaPop ++ "\nreset: " ++ show viaReset

concreteTests :: TestTree
concreteTests = testGroup "concrete"
  [ goldenString "regress_tupleFloatOrder" $ pure $ unlines $ "(x,y)  (x < y,x <= y,x > y,x >= y)" :
      [ show (a, b) ++ "  " ++ show (x .< y, x .<= y, x .> y, x .>= y)
      | (a, b) <- pairs, let x = literal a, let y = literal b ]
  , testCase "literal tuple ordering agrees with Haskell" $
      forM_ pairs $ \(a, b) -> do
        let x = literal a
            y = literal b
        assertEqual (show (a, b)) (Just True)     (unliteral (matches a b x y))
        assertEqual (show (a, b)) (Just (a == b)) (unliteral (x .== y))
        assertEqual (show (a, b)) (Just (a /= b)) (unliteral (x ./= y))
  , testCase "symbolic tuple ordering agrees with Haskell" $
      assertIsThm $ \(x :: STuple Float Integer) y ->
        sAnd [x .=== literal a .&& y .=== literal b
              .=> (matches a b x y .&& (x .== y .<=> literal (a == b)) .&& (x ./= y .<=> literal (a /= b)))
             | (a, b) <- pairs]
  , testCase "ordering of tuples of symbolic fields agrees with Haskell" $
      assertIsThm $ \(x :: STuple Float Integer) y ->
        sAnd [x .=== literal a .&& y .=== literal b .=> matches a b (untuple x) (untuple y) | (a, b) <- pairs]
  , testCase "NaN ordering for scalars and larger tuples" $ do
      let n = nan :: Double
          z = 0   :: Double
          check f a b = assertEqual (show (a, b)) (Just True) $ unliteral $ matches a b (f a) (f b)
      check literal n z
      check literal (z,n) (1,z)
      check literal (z,n) (z,z)
      check (untuple . literal) (z,n,z)         (z,z,z)
      check (untuple . literal) (z,z,z,n)       (z,z,z,z)
      check (untuple . literal) (n,z,z,z,z)     (z,z,z,z,z)
      check (untuple . literal) (z,n,z,z,z,z)   (z,z,z,z,z,z)
      check (untuple . literal) (z,z,n,z,z,z,z) (z,z,z,z,z,z,z)
      check literal (z,z,z,n,z,z,z,z) (z,z,z,z,z,z,z,z)
  , testCase "nested symbolic tuple ordering agrees with Haskell" $
      assertIsThm $ \(x :: SBV ((Float, Integer), Integer)) y ->
        let a = ((nan, 1), 0)
            b = ((2,   2), 1)
        in x .=== literal a .&& y .=== literal b .=> (matches a b x y .&& matches a b (untuple x) (untuple y))
  , testCase "nested tuple with signed zero" $
      assertEqual "last field" (Just True) $ unliteral $
        literal ((0 :: Double, 1 :: Integer), False) .< literal ((-0, 1), True)
  , testCase "symbolic list in final tuple field" $
      rejects "Cannot order symbolic lists" $
        prove $ \(x :: STuple Integer [Integer]) y -> x .< y
  , testCase "NaN in last field" $
      assertEqual "unordered" (Just False) $ unliteral $
        literal (1 :: Integer, nan :: FPHalf) .< literal (1, 2)
  , goldenString "regress_nanOrder" $ do
      let n = literal nan :: SFloat
          v = 2 :: SFloat
          row desc a b = take 22 (desc ++ repeat ' ') ++ show (a .< b, a .<= b, a .> b, a .>= b)
      pure $ unlines [ "x = NaN, y = 2        (<,<=,>,>=)"
                     , row "x vs y"               n v
                     , row "(x,1) vs (y,2)"       (n, 1 :: SInteger) (v, 2)
                     , row "Just x vs Just y"     (Just n) (Just v)
                     , row "Left x vs Left y"     (left n) (left v)
                     , row "[x] vs [y]"           [n] [v]
                     , row "x :| [] vs y :| []"   (n :| []) (v :| [])
                     , row "0 :| [x] vs 0 :| [y]" (0 :| [n]) (0 :| [v])
                     ]
  , testGroup "GHC ordering"
      [ testCase nm $ assertIsThm $ \(x :: SFloat) y ->
          sAnd [x .=== literal a .&& y .=== literal b .=> p a b x y | (a,b) <- samples]
      | (nm, p) <-
          [ ("Float",           matches)
          , ("Maybe",           \a b x y -> matches (Just a) (Just b) (Just x) (Just y))
          , ("SMaybe",          \a b x y -> matches (Just a) (Just b) (M.sJust x) (M.sJust y))
          , ("Either",          \a b x y -> matches (left a) (left b) (left x) (left y))
          , ("SEither",         \a b x y -> matches (left a) (left b) (E.sLeft x :: SEither Float Integer) (E.sLeft y))
          , ("list",            \a b x y -> matches [a] [b] [x] [y])
          , ("list prefix",     \a b x y -> matches [a,1] [b,2] [x,1] [y,2])
          , ("nested lists",    \a b x y -> matches [[a]] [[b]] [[x]] [[y]])
          , ("list of pairs",   \a b x y -> matches [(a,a)] [(b,b)] [(x,x)] [(y,y)])
          , ("pair prefix",     \a b x y -> matches ([a],a) ([b],b) ([x],x) ([y],y))
          , ("pair suffix",     \a b x y -> matches (a,[a]) (a,[b]) (x,[x]) (x,[y]))
          , ("NonEmpty head",   \a b x y -> matches (a :| []) (b :| []) (x :| []) (y :| []))
          , ("NonEmpty tail",   \a b x y -> matches (0 :| [a]) (0 :| [b]) (0 :| [x]) (0 :| [y]))
          , ("list of Maybe",   \a b x y -> matches [Just a] [Just b] [M.sJust x] [M.sJust y])
          , ("list of Either",  \a b x y -> matches [Right a :: Either Integer Float] [Right b]
                                                 [E.sRight x :: SEither Integer Float] [E.sRight y])
          , ("tuple of Maybe",  \a b x y -> matches (Just a, a) (Just b, b) (tuple (M.sJust x, x)) (tuple (M.sJust y, y)))
          , ("tuple of Either", \a b x y -> matches (a, left a) (b, left b)
                                                 (tuple (x, E.sLeft x :: SEither Float Float)) (tuple (y, E.sLeft y)))
          , ("Maybe extrema",   \a b x y -> smin (M.sJust x) (M.sJust y) .=== literal (min (Just a) (Just b))
                                    .&& smax (M.sJust x) (M.sJust y) .=== literal (max (Just a) (Just b)))
          , ("list extrema",    \a b x y -> smin [x] [y] .=== map literal (min [a] [b])
                                     .&& smax [x] [y] .=== map literal (max [a] [b]))
          ]
      ]
  , testCase "literal SList ordering agrees with Haskell" $
      forM_ samples $ \(a,b) -> do
        checkLiteral [a] [b]
        checkLiteral [a,a] [b]
        checkLiteral [[a]] [[b]]
        checkLiteral [Just a] [Just b]
        checkLiteral [left a] [left b]
        checkLiteral (Just a, a) (Just b, b)
        checkLiteral (a, left a) (b, left b)
        checkLiteral [(a,a)] [(b,b)]
        checkLiteral ([a],a) ([b],b)
        checkLiteral (0 :: Integer,[a]) (0,[b])
  , testCase "typed and dynamic float extrema agree" $ do
      let check :: (IEEEFloating a, Num (SBV a)) => SBV a -> Assertion
          check n = forM_ [(fpMin, D.svFPMin, 1), (fpMax, D.svFPMax, 2)] $ \(typed, dynamic, extreme) -> do
            let both a b = [typed a b, SBV (dynamic (unSBV a) (unSBV b))]
            forM_ [(n,2,2), (2,n,2), (n,n,n), (0,0,0), (-0,-0,-0), (1,2,extreme), (2,1,extreme)] $ \(a,b,want) ->
              forM_ (both a b) $ \v -> assertEqual "folded extremum" (Just True) (unliteral (v .=== want))
            forM_ [(0,-0), (-0,0)] $ \(a,b) -> forM_ (both a b) $ \v -> do
              assert $ isSymbolic v
              assertIsThm $ fpIsZero v
      check (literal nan :: SFloat)
      check (literal nan :: SDouble)
      check (literal nan :: SFPHalf)
  , testGroup "dynamic signed zero"
      [ testCase (op ++ " " ++ show k) $ do
          let p = D.svFPZero k False
              n = D.svFPZero k True
          forM_ [(p,n), (n,p)] $ \(x,y) -> do
            let isZeroResult = SBV (D.svFPIsZero (f x y)) :: SBool
            assert $ isSymbolic isZeroResult
            assertIsThm isZeroResult
            assertEqual "same sign" (Just True) $ D.svAsBool $ D.svStrongEqual (f x x) x
      | (op, f) <- [("min", D.svFPMin), ("max", D.svFPMax)], k <- [KFloat, KDouble, KFP 5 11] ]
  , testCase "negate and abs of an algebraic root" $ do
      r <- sat $ \(x :: SReal) -> x * x .== 2 .&& x .> 0
      case extractModel r of
        Nothing -> assertFailure $ show r
        Just v  -> do let x = literal v :: SReal
                      assertIsThm $ negate x .< 0 .&& abs x .== x .&& abs (negate x) .== x
                      assert $ isConcrete (abs (negate (3/2 :: SReal)))
  , testCase "popCount on Integer" $
      forM_ [0, 5, -1, -5, 2^(100 :: Int) + 5] $ \n ->
        assertEqual (show n) (popCount n) (popCount (literal n :: SInteger))
  , testCase "unbounded shift amount" $ do
      let huge = 2^(70 :: Int) :: SInteger
      assertEqual "left"     (Just 0)    $ unliteral $ sShiftLeft  (1 :: SWord8) huge
      assertEqual "right"    (Just 0)    $ unliteral $ sShiftRight (7 :: SWord8) huge
      assertEqual "signed"   (Just (-1)) $ unliteral $ sShiftRight (-2 :: SInt8) huge
      assertEqual "negative" (Just 3)    $ unliteral $ sShiftLeft  (3 :: SWord8) (-huge)
      assertEqual "small"    (Just 6)    $ unliteral $ sShiftLeft  (3 :: SWord8) (1 :: SInteger)
  , testCase "zero divisor" $ do
      rejects "strictly positive" $ evaluate $ sDivides 0 5
      rejects "strictly positive" $ sat $ \(x :: SInteger) -> sDivides 0 x
      assertEqual "positive divisor" (Just True) $ unliteral $ sDivides 5 (-10)
  ]
  where samples :: [(Float, Float)]
        samples = [(nan,2), (2,nan), (nan,nan), (0,-0), (-0,0), (1,2), (2,1), (1,1)]

        left :: a -> Either a a
        left = Left

        checkLiteral :: (Ord a, Show a, SymVal a, OrdSymbolic (SBV a)) => a -> a -> Assertion
        checkLiteral a b = assertEqual (show (a,b)) (Just True) $ unliteral $ matches a b (literal a) (literal b)

        matches :: (Ord a, OrdSymbolic b) => a -> a -> b -> b -> SBool
        matches a b x y = sAnd [x .<  y .<=> literal (a <  b), x .<= y .<=> literal (a <= b)
                               ,x .>  y .<=> literal (a >  b), x .>= y .<=> literal (a >= b)]

        pairs :: [((Float, Integer), (Float, Integer))]
        pairs = [((0, 1), (2, 2)), ((0, 1), (-0, 2)), ((-0, 2), (0, 1)), ((-0, 1), (0, 1))
                ,((nan, 1), (2, 2)), ((2, 2), (nan, 1)), ((nan, 1), (nan, 2))]
