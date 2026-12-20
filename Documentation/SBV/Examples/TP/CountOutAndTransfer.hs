-----------------------------------------------------------------------------
-- |
-- Module    : Documentation.SBV.Examples.TP.CountOutAndTransfer
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Shows that COAT (Count-out-and-transfer) trick preserves order of cards.
-- Quoting Colm Mulcahy's /Mathematical Card Magic: Fifty-Two New Effects/ (CRC Press, 2013):
--
-- /Given a packet of n cards, COATing k cards refers to counting out that many from the top into a pile, thus reversing their order, and transferring those as a unit to the bottom./
--
-- We show that if you COAT 4 times where @k@ is at least @n/2@ for a deck of size @n@, then the deck remains in the same order.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Documentation.SBV.Examples.TP.CountOutAndTransfer where

import Prelude hiding (length, take, drop, splitAt, reverse, (++))

import Data.SBV
import Data.SBV.List
import Data.SBV.TP

import qualified Documentation.SBV.Examples.TP.Lists as Lists

-- | Count out the top @k@ cards, reverse their order, and move them to the bottom.
coat :: SymVal a => SInteger -> SList a -> SList a
coat k cards = drop k cards ++ reverse (take k cards)

-- | COAT 4 times.
fourCoat :: SymVal a => SInteger -> SList a -> SList a
fourCoat k = coat k . coat k . coat k . coat k

-- | Cards need not be distinct.
type Deck = SList Integer

-- | Four transfers restore any deck when @2*k >= length deck@.
--
-- Count out the first @k@ cards, leaving a suffix @c@. Since we counted out
-- at least half the deck, we can split the counted cards into @a@ and @b@
-- with @a@ as long as @c@. If @k@ exceeds the deck size, both ends are empty.
--
-- Write @a'@ for the reverse of @a@. Each transfer reverses the first two
-- blocks and moves them behind the third. The ends stay equally long, so
-- the same cut works at every step.
--
-- @
--     a   b   c
--     c   b'  a'
--     a'  b   c'
--     c'  b'  a
--     a   b   c
-- @
--
-- >>> Data.SBV.TP.runTP coatCheck
-- Lemma: revApp              Q.E.D.
-- Lemma: revLen              Q.E.D.
-- Lemma: revRev              Q.E.D.
-- Lemma: coatStep
--   Step: 1                  Q.E.D.
--   Step: 2                  Q.E.D.
--   Result:                  Q.E.D.
-- Lemma: fourCoat
--   Step: 1                  Q.E.D.
--   Step: 2                  Q.E.D.
--   Step: 3                  Q.E.D.
--   Step: 4                  Q.E.D.
--   Result:                  Q.E.D.
-- Functions proven terminating: sbv.reverse
-- [Proven] fourCoat :: Ɐdeck ∷ [Integer] → Ɐk ∷ Integer → Bool
coatCheck :: TP (Proof (Forall "deck" [Integer] -> Forall "k" Integer -> SBool))
coatCheck = do
   revApp <- recall $ Lists.revApp @Integer
   revLen <- recall $ Lists.revLen @Integer
   revRev <- recall $ Lists.revRev @Integer

   -- A single transfer counts out exactly a ++ b, even when k exceeds the deck size.
   let cut k a b c = length (a ++ b) .== smin k (length (a ++ b ++ c))

   coatStep <- calcWith cvc5 "coatStep"
               (\(Forall @"k" k) (Forall @"a" (a :: Deck)) (Forall @"b" b) (Forall @"c" c) ->
                  cut k a b c .=> coat k (a ++ b ++ c) .== c ++ reverse b ++ reverse a) $
               \k a b c -> [cut k a b c] |- coat k (a ++ b ++ c)
                                         =: c ++ reverse (a ++ b)
                                         ?? revApp `at` (Inst @"xs" a, Inst @"ys" b)
                                         =: c ++ reverse b ++ reverse a
                                         =: qed

   calcWith cvc5 "fourCoat"
     (\(Forall deck) (Forall k) -> 2*k .>= length deck .=> fourCoat k deck .== deck) $
     \deck k ->
        let (ab, c) = splitAt k deck
            (a, b)  = splitAt (length c) ab
            ra      = reverse a
            rb      = reverse b
            rc      = reverse c
            f       = coat k
        in [2*k .>= length deck] |- fourCoat k deck
                                 ?? coatStep `at` (Inst @"k" k, Inst @"a" a,  Inst @"b" b,  Inst @"c" c)
                                 =: f (f (f (c ++ rb ++ ra)))
                                 -- Since 2*k >= length deck, ab has enough cards for a
                                 -- to match c in length. Thus c ++ rb is as long as a ++ b.
                                 ?? length a .== length c
                                 ?? coatStep `at` (Inst @"k" k, Inst @"a" c,  Inst @"b" rb, Inst @"c" ra)
                                 ?? revLen
                                 ?? revRev
                                 =: f (f (ra ++ b ++ rc))
                                 ?? coatStep `at` (Inst @"k" k, Inst @"a" ra, Inst @"b" b,  Inst @"c" rc)
                                 ?? revLen
                                 ?? revRev
                                 =: f (rc ++ rb ++ a)
                                 ?? coatStep `at` (Inst @"k" k, Inst @"a" rc, Inst @"b" rb, Inst @"c" a)
                                 ?? revLen
                                 ?? revRev
                                 =: deck
                                 =: qed
