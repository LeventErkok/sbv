-----------------------------------------------------------------------------
-- |
-- Module    : Documentation.SBV.Examples.TP.AllHorsesAreNotTheSameColor
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- The classic false theorem: All horses are the same color. The "proof" is
-- by induction on the number of horses: A single horse is trivially of the
-- same color as itself. Given @n+1@ horses, set the first one aside: The
-- remaining @n@ are of the same color by the induction hypothesis. Now set the
-- last one aside instead: The first @n@ are of the same color too. Since
-- these two groups overlap, all @n+1@ horses must be of the same color.
--
-- The argument is flawed, of course: The two groups do not overlap when there are
-- exactly two horses. We model the horses as a list of integers (the colors), and
-- see how SBV rejects the proof, pinpointing the flaw with a counterexample.
-----------------------------------------------------------------------------

{-# LANGUAGE CPP                 #-}
{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE QuasiQuotes         #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Documentation.SBV.Examples.TP.AllHorsesAreNotTheSameColor where

import Prelude hiding (length, tail, init)

import Control.Monad (void)

import Data.SBV
import Data.SBV.List
import Data.SBV.TP

#ifdef DOCTEST
-- $setup
-- >>> :set -XScopedTypeVariables
-- >>> import Data.SBV.TP
-- >>> import Control.Exception
#endif

-- * The claim

-- | Are all the elements of the list the same? That is, are all the horses of the same color?
allSame :: SList Integer -> SBool
allSame = smtFunction "allSame"
        $ \xs -> [sCase| xs of
                    a : rest@(b : _) -> a .== b .&& allSame rest
                    _                -> sTrue
                 |]

-- | The claim is false, and SBV has no trouble finding two horses of different colors
-- if we ask it directly:
--
-- >>> allHorsesAreTheSameColor `catch` (\(_ :: SomeException) -> pure ())
-- Lemma: allHorsesAreTheSameColor
-- *** Failed to prove allHorsesAreTheSameColor.
-- Falsifiable. Counterexample:
--   xs = [6,5,17] :: [Integer]
allHorsesAreTheSameColor :: IO ()
allHorsesAreTheSameColor = runTP $
   void $ lemma "allHorsesAreTheSameColor"
                (\(Forall @"xs" xs) -> allSame xs)
                []

-- * The classic argument

-- | The classic argument, by strong induction on the number of horses. If there is at most one
-- horse, there is nothing to do. Otherwise, we use the induction hypothesis twice: Once for all the
-- horses but the first, and once for all the horses but the last. Both uses are legitimate, as both
-- groups have fewer horses. What does not follow is the conclusion: SBV fails to prove the
-- final step, and the counterexample has exactly two horses, which is where the two groups
-- fail to overlap.
--
-- >>> classicArgument `catch` (\(_ :: SomeException) -> pure ())
-- Inductive lemma (strong): allHorsesAreTheSameColor
--   Step: Measure is non-negative                       Q.E.D.
--   Step: 1 (2 way case split)
--     Step: 1.1                                         Q.E.D.
--     Step: 1.2.1                                       Q.E.D.
--     Step: 1.2.2
-- *** Failed to prove allHorsesAreTheSameColor.1.2.2.
-- Falsifiable. Counterexample:
--   xs = [10,9] :: [Integer]
classicArgument :: IO ()
classicArgument = runTP $
   void $ sInduct "allHorsesAreTheSameColor"
                  (\(Forall @"xs" xs) -> allSame xs)
                  (length, []) $
                  \ih xs -> [] |- allSame xs
                               =: cases [ length xs .<= 1 ==> trivial
                                        , length xs .>  1 ==> allSame xs
                                                           ?? ih `at` Inst @"xs" (tail xs)
                                                           ?? ih `at` Inst @"xs" (init xs)
                                                           =: sTrue
                                                           =: qed
                                        ]

-- * What the argument does show

-- | The overlap argument is perfectly fine when there are at least three horses: If all but
-- the first are of the same color, and all but the last are of the same color, then they are
-- all of the same color. It is only the step from one horse to two that fails. We have:
--
-- >>> runTP overlap
-- Lemma: overlap      Q.E.D.
-- Functions proven terminating: allSame
-- [Proven] overlap :: Ɐxs ∷ [Integer] → Bool
overlap :: TP (Proof (Forall "xs" [Integer] -> SBool))
overlap = lemma "overlap"
                (\(Forall @"xs" xs) -> length xs .>= 3 .&& allSame (tail xs) .&& allSame (init xs) .=> allSame xs)
                []
