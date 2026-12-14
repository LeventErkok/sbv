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
{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-unused-top-binds #-}

module TestSuite.Basics.Regressions(tests) where

import Utils.SBVTestFramework

import Data.SBV.Control
import Data.SBV.Internals (showTDiff)
import Data.SBV.Tools.BVOptimize (maxBV)

import qualified Data.SBV.Char   as C
import qualified Data.SBV.List   as L
import qualified Data.SBV.RegExp as R
import qualified Data.SBV.Set    as S
import qualified Data.SBV.Maybe  as M
import qualified Data.SBV.Either as E
import Data.SBV.Tuple ((^.), _1)

import Control.Monad.Except (catchError)

import Control.Exception (try, evaluate, SomeException)
import Data.List         (isPrefixOf)
import System.FilePath   ((</>))
import System.IO.Temp    (withSystemTempDirectory)

-- | A type with a character field, and a field that is another ADT
data Tag = Tag Char (Maybe Bool)

mkSymbolic [''Tag]

-- | A type that takes a parameter, to nest in itself: Not a recursive type. It has one constructor, so there is
-- no other way to make a value of it than to go through the parameter.
data Wrap a = Wrap a Integer

mkSymbolic [''Wrap]

-- | A type with a character, and a field where a type is nested in itself
data Tag2 = Tag2 Char (Wrap (Wrap Bool))

mkSymbolic [''Tag2]

-- | A type nested in itself nine deep, as a type and as a field
type Wrap9 a = Wrap (Wrap (Wrap (Wrap (Wrap (Wrap (Wrap (Wrap (Wrap a))))))))

data Tag9 = Tag9 Char (Wrap9 Bool)

mkSymbolic [''Tag9]

-- | The same type used nine deep next to a short use of it, in either order; and nine deep around a parameter
data ShortFirst = ShortFirst Char (Wrap Integer) (Wrap9 Bool)
data LongFirst  = LongFirst  Char (Wrap9 Bool) (Wrap Integer)
data Param a    = Param Char (Wrap9 a)

mkSymbolic [''ShortFirst]
mkSymbolic [''LongFirst]
mkSymbolic [''Param]

-- | A recursive type with a character, where the first constructor leads back to the type
data Tr = TrF Tr Tr | TrL Char

mkSymbolic [''Tr]

-- | A recursive type that uses itself at a larger type each time, so no instance of it ever repeats
data Grow a = Grow (Grow (a, a)) Integer | Stop Char

mkSymbolic [''Grow]

-- | A recursive type that uses itself at another type, but only once: After one step the type repeats. Nested in itself nine deep.
data Stable a b = End Char a b | Next a (Stable a (a, a))

mkSymbolic [''Stable]

type St a  = Stable a Bool
type St9 a = St (St (St (St (St (St (St (St (St a))))))))

-- | Two types that are recursive with each other, where only the second one grows: The way back to the first is at a fixed type.
-- The first one nested in itself nine deep. The second one has the constructor that grows first, so making a value of it
-- has to run into the limit before it gets to the one that ends.
data Outer a = OutEnd Char a | OutStep a (Inner a)
data Inner b = InStep (Inner (b, b)) | InEnd Char b | Back (Outer Bool)

mkSymbolic [''Outer, ''Inner]

type Outer9 a = Outer (Outer (Outer (Outer (Outer (Outer (Outer (Outer (Outer a))))))))

-- | A float inside an ADT, and that ADT inside another: Used to check that sets of these are not accepted.
data NumF = NumF Float | NoNumF deriving (Eq, Ord)
data BoxF = BoxF NumF  | NoBoxF deriving (Eq, Ord)

mkSymbolic [''NumF]
mkSymbolic [''BoxF]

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

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Regressions"
   [ -- A backslash in a string is a character like any other, it does not start an escape sequence
     run "regress_strBackslash"   $ show <$> proveWith z3 (\(s :: SString) -> s .== literal "\\u{41}" .=> s .== literal "A")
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
   , run "regress_setFullChar"    $ show <$> satWith   z3 (\(s :: SSet Char) -> S.isFull s)
   , run "regress_setComplRat"    $ show <$> proveWith z3 (\(s :: SSet Rational) t -> t ./= S.complement s)

     -- A set whose elements contain a character
   , run "regress_setTupleChar"   $ show <$> satWith   z3 (\(s :: SSet (Char, Bool)) x -> x `S.member` s)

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
   , run "regress_accArray"       $ show <$> satWith z3 (\(a :: SArray Integer Char) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
   , run "regress_accArrayCVC5"   $ show <$> satWith cvc5 (\(a :: SArray Integer Char) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
   , run "regress_accArrayTag"    $ do r1 <- satWith z3   (\(a :: SArray Integer Tag) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r2 <- satWith z3   (\(i :: SInteger) -> C.ord (getTag_1 (readArray (M.fromJust (M.sNothing :: SMaybe (ArrayModel Integer Tag))) i)) .< 0)
                                       r3 <- satWith z3   (\(l :: SList (ArrayModel Integer Tag)) -> L.length l .== 1 .&& readArray (l `L.elemAt` 0) 0 ./= readArray (L.head l) 0)
                                       r4 <- satWith cvc5 (\(a :: SArray Integer Tag) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       pure $ show (r1, r2, r3, r4)
   , run "regress_accArrayWrap"   $ do r1 <- satWith z3   (\(a :: SArray Integer (Wrap (Wrap Char))) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r2 <- satWith cvc5 (\(a :: SArray Integer (Wrap (Wrap Char))) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r3 <- satWith z3   (\(a :: SArray Integer Tag2) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r4 <- satWith z3   (\(i :: SInteger) -> C.ord (getTag2_1 (readArray (M.fromJust (M.sNothing :: SMaybe (ArrayModel Integer Tag2))) i)) .< 0)
                                       pure $ show (r1, r2, r3, r4)
   , run "regress_accArrayDeep"   $ do r1 <- satWith z3   (\(a :: SArray Integer (Wrap9 Char)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r2 <- satWith cvc5 (\(a :: SArray Integer (Wrap9 Char)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r3 <- satWith z3   (\(a :: SArray Integer Tag9) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       pure $ show (r1, r2, r3)
   , run "regress_accArrayOrder"  $ do r1 <- satWith z3   (\(a :: SArray Integer ShortFirst)      -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r2 <- satWith z3   (\(a :: SArray Integer LongFirst)       -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r3 <- satWith z3   (\(a :: SArray Integer (Param Bool))    -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r4 <- satWith z3   (\(a :: SArray Integer (Param Integer)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r5 <- satWith cvc5 (\(a :: SArray Integer ShortFirst)      -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r6 <- satWith cvc5 (\(a :: SArray Integer (Param Bool))    -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       pure $ show (r1, r2, r3, r4, r5, r6)
   , run "regress_accArrayGrow"   $ show <$> satWith z3 (\(a :: SArray Integer (Grow Bool)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
   , run "regress_accArrayStable" $ do r1 <- satWith z3   (\(a :: SArray Integer (St9 Bool)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r2 <- satWith cvc5 (\(a :: SArray Integer (St9 Bool)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       pure $ show (r1, r2)
   , run "regress_accArrayMutual" $ do r1 <- satWith z3   (\(a :: SArray Integer (Outer9 Bool)) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r2 <- satWith z3   (\(a :: SArray Integer (Inner Bool))  -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       pure $ show (r1, r2)
   , run "regress_accArrayRec"    $ do r1 <- satWith z3   (\(a :: SArray Integer Tr) -> readArray (M.fromJust (M.sJust a)) 0 ./= readArray a 0)
                                       r2 <- satWith z3   (\(i :: SInteger) -> let t = readArray (M.fromJust (M.sNothing :: SMaybe (ArrayModel Integer Tr))) i
                                                                               in isTrL t .&& C.ord (getTrL_1 t) .< 0)
                                       pure $ show (r1, r2)
   , run "regress_nthTag"         $ show <$> satWith z3 (\(x :: SBV Tag) -> L.elemAt (L.singleton x) 0 ./= x)
   , run "regress_nthTagChar"     $ show <$> satWith z3 (C.ord (getTag_1 (L.elemAt (literal [] :: SList Tag) 0)) .< 0)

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

     -- Complement of a concrete set of characters can be used concretely, but not sent to the solver, nor applied to a symbolic set
   , run "regress_complConcrete"  $ pure $ show (literal 'a' `S.member` S.complement (S.empty :: SSet Char))
   , run "regress_complLiteral"   $ show <$> satWith z3 (\(s :: SSet Char) -> s .== S.complement (S.empty :: SSet Char))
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
   , run "regress_complSymbolic"  $ show <$> satWith z3 (\(s :: SSet Char) -> s .== S.complement s)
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
