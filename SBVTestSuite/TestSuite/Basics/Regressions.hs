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
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Regressions(tests) where

import Utils.SBVTestFramework

import Data.SBV.Control
import Data.SBV.Internals (showTDiff)
import Data.SBV.Tools.BVOptimize (maxBV)

import qualified Data.SBV.Char   as C
import qualified Data.SBV.List   as L
import qualified Data.SBV.RegExp as R
import qualified Data.SBV.Set    as S

import Control.Exception (try, evaluate, SomeException)
import System.FilePath   ((</>))
import System.IO.Temp    (withSystemTempDirectory)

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
   ]
