-----------------------------------------------------------------------------
-- |
-- Module    : Documentation.SBV.Examples.Lists.CountOutAndTransfer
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

{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Documentation.SBV.Examples.Lists.CountOutAndTransfer where

import Prelude hiding (length, take, drop, reverse, (++))
import qualified Prelude as P

import Data.SBV
import Data.SBV.List

-- | Count-out-and-transfer (COAT): Take @k@ cards from top, reverse it,
-- and put it at the bottom of a deck.
coat :: SymVal a => SInteger -> SList a -> SList a
coat k cards = drop k cards ++ reverse (take k cards)

-- | COAT 4 times.
fourCoat :: SymVal a => SInteger -> SList a -> SList a
fourCoat k = coat k . coat k . coat k . coat k

-- | A deck is simply a list of integers. Note that a regular deck will have
-- distinct cards, we do not impose this in our proof. That is, the
-- proof works regardless whether we put duplicates into the deck, which
-- generalizes the theorem.
type Deck = SList Integer

-- | Key property of COATing. If you take a deck of size @n@, and
-- COAT it 4 times, then the deck remains in the same order. The COAT
-- factor, @k@, must be at least half the size of the deck.
--
-- Note that the proof time increases significantly with @n@.
-- Here's a proof for deck size of 6, for all @k@ >= @3@.
--
-- >>> coatCheck 6
-- Q.E.D.
--
-- It's interesting to note that one can also express this theorem
-- by making @n@ symbolic as well. However, doing so definitely requires
-- an inductive proof, and the SMT-solver doesn't handle this case
-- out-of-the-box, running forever.
coatCheck :: Integer -> IO ThmResult
coatCheck n = proveWith z3{satCmd = cmd} $ do
     -- The size is known. Expose the spine so Z3 can unfold reverse,
     -- leaving every card and the transfer count symbolic.
     cards <- sIntegers ["card" P.++ show i | i <- [1..n]]
     let deck :: Deck
         deck = P.foldr (.:) nil cards
     k <- free "k"

     constrain $ length deck .== literal n
     constrain $ 2*k .>= literal n

     -- Split at the end of the deck. Every count at least n reverses
     -- the whole deck, so two transfers already restore it in that case.
     let backwards = P.foldr (.:) nil (P.reverse cards)
         partial = [deck ./= fourCoat (literal i) deck | i <- [(n+1) `div` 2 .. n-1]]
         whole = k .>= literal n .&& (coat k deck ./= backwards .|| coat k backwards ./= deck)
     pure $ sNot (sOr (whole : partial))
  where
    -- Check each transfer count separately. For decks with fewer
    -- than two cards there might be no disjunction to split.
    cmd = "(check-sat-using (then simplify (or-else split-clause skip) smt))"
