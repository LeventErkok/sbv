-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.TPSoundness
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Attempts at fooling TP into proving a false theorem: All horses are the same
-- color, i.e., all the elements of any list of integers are equal. Each test here
-- is an exploit that used to get a @[Proven]@ out of SBV for this claim, without
-- using sorry, axioms, quick-check, or unchecked termination. They must all be rejected.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE QuasiQuotes         #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.TPSoundness(tests) where

import Utils.SBVTestFramework

import Data.SBV.TP

import Control.Exception (try, ErrorCall(..))
import Data.Typeable     (Typeable)

-- | Run an exploit. The gold file should show SBV rejecting it. The exploit receives a function
-- to prepare the solvers it wants to use, so that all the output lands in the gold file.
exploit :: Typeable a => TestName -> ((SMTConfig -> SMTConfig) -> TP (Proof a)) -> TestTree
exploit nm prf = goldenCapturedIO nm $ \rf -> do
   let using cfg = cfg { redirectVerbose = Just rf }
   res <- try $ runTPWith (using z3) (prf using)
   appendFile rf $ case res of
                     Left (ErrorCall msg) -> "\nREJECTED:\n" ++ msg ++ "\n"
                     Right p              -> "\nSBV WAS FOOLED: " ++ show p ++ "\n"

-- Test suite
tests :: TestTree
tests = testGroup "Basics.TPSoundness"
   [ exploit "tpSound_cacheClash"       cacheClash
   , exploit "tpSound_terminationClash" terminationClash
   ]

-- | Are all the elements of the list the same?
allSame :: SList Integer -> SBool
allSame = smtFunction "allSame"
        $ \xs -> [sCase| xs of
                    []         -> sTrue
                    [_]        -> sTrue
                    a : b : cs -> a .== b .&& allSame (b .: cs)
                 |]

-- | The type of the false theorem.
type Horses = Forall "xs" [Integer] -> SBool

-- | Once we have a proof of falsehood, the false theorem follows.
horses :: Proof a -> TP (Proof Horses)
horses oops = lemma "allHorsesAreTheSameColor"
                    (\(Forall xs) -> allSame xs)
                    [proofOf oops]

-- | The proof cache used by 'recall' used to fingerprint a proposition by its expression DAG only, in which
-- a call to a defined function is recorded by the name of the function. Two functions that share a name are flagged
-- if they meet in the same solver session, but each lemma runs in its own session. So we prove a triviality about
-- an impostor @allSame@ that always returns true, and then 'recall' the real thing.
cacheClash :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
cacheClash _ = do
   let impostor :: SList Integer -> SBool
       impostor = smtFunction "allSame" $ \_ -> sTrue

   _ <- lemma "harmless"
              (\(Forall @"xs" xs) -> impostor xs)
              []

   recall $ lemma "allHorsesAreTheSameColor"
                  (\(Forall @"xs" xs) -> allSame xs)
                  []

-- | Once a function is proven terminating, SBV remembers this by the name of the function, for the rest
-- of the run. A later lemma that used a different function with the same name used to skip the termination check.
-- So we first use a terminating function named @f@, and then a non-terminating one with the same name. The
-- definition of the latter is inconsistent: It says @f@ is always positive, and goes down by one each time
-- we go up by one. So, going up by @f b@ gets us to zero.
terminationClash :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
terminationClash using = do
   let good, evil :: SInteger -> SInteger
       good = smtFunction "f" $ \x -> ite (x .<= 0) 0 (good (x - 1))
       evil = smtFunction "f" $ \x -> 1 + abs (evil (x + 1))

       c = using cvc5

   _ <- lemmaWith c "harmless"
                  (\(Forall @"x" x) -> good x .>= 0 .|| good x .< 0)
                  []

   pos <- lemmaWith c "evilPos"
                    (\(Forall @"x" x) -> evil x .>= 1)
                    []

   stp <- lemmaWith c "evilStep"
                    (\(Forall @"x" x) -> evil (x + 1) .== evil x - 1)
                    [proofOf pos]

   lin <- inductWith c "evilLin"
                     (\(Forall @"n" n) (Forall @"b" b) -> n .>= 0 .=> evil (b + n) .== evil b - n) $
                     \ih n b -> [n .>= 0] |- evil (b + (n + 1))
                                          =: evil ((b + n) + 1)
                                          ?? stp `at` Inst @"x" (b + n)
                                          =: evil (b + n) - 1
                                          ?? ih `at` Inst @"b" b
                                          =: evil b - (n + 1)
                                          =: qed

   oops <- calcWith c "false"
                    (\(Forall @"b" (_ :: SInteger)) -> sFalse) $
                    \b -> [] |- sTrue
                             ?? pos `at` Inst @"x" b
                             ?? pos `at` Inst @"x" (b + evil b)
                             ?? lin `at` (Inst @"n" (evil b), Inst @"b" b)
                             =: sFalse
                             =: qed

   horses oops
