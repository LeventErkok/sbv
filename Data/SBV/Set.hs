-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Set
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- A collection of set utilities, useful when working with symbolic sets.
-- To the extent possible, the functions in this module follow those
-- of "Data.Set" so importing qualified is the recommended workflow.
--
-- Note that unlike "Data.Set", SBV sets can be infinite, represented
-- as a complement of some finite set. This means that a symbolic set
-- is either finite, or its complement is finite. (If the underlying
-- domain is finite, then obviously both the set itself and its complement
-- will always be finite.) Therefore, there are some differences in the API
-- from Haskell sets. For instance, you can take the complement of any set,
-- which is something you cannot do in Haskell! Conversely, you cannot compute
-- the size of a symbolic set (as it can be infinite!), nor you can turn
-- it into a list or necessarily enumerate its elements.
--
-- Sets of floats follow "Data.Set" as well: The two zeros are the same element,
-- and @NaN@ is never an element of a set, not even of the full set. Inserting
-- @NaN@ does nothing. (In Haskell, a set does not work as a set anymore once a
-- @NaN@ is inserted, so there is nothing to follow there.) This is supported for
-- sets of floats, but not for sets whose elements have floats inside them, such
-- as a set of tuples: Those cannot be used in proofs.
-----------------------------------------------------------------------------

{-# LANGUAGE CPP                 #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.Set (
        -- * Constructing sets
          empty, full, universal, singleton, fromList, complement

        -- * Equality of sets
        -- $setEquality

        -- * Insertion and deletion
        , insert, delete

        -- * Query
        , member, notMember, null, isEmpty, isFull, isUniversal, isSubsetOf, isProperSubsetOf, disjoint

        -- * Combinations
        , union, unions, intersection, intersections, difference, (\\)

        ) where

import Prelude hiding (null)

import Data.Proxy (Proxy(Proxy))
import qualified Data.Set as Set

import Control.Monad (foldM)

import Data.SBV.Core.Data
import Data.SBV.Core.Model (ite)
import Data.SBV.Core.Symbolic (SetOp(..))

import Data.SBV.Core.Kind
import Data.SBV.Core.Concrete (setNonElements, canonicalSetElement, canonicalSetElements)

#ifdef DOCTEST
-- $setup
-- >>> -- For doctest purposes only:
-- >>> import Prelude hiding(null)
-- >>> import Data.SBV hiding(complement)
-- >>> import Data.SBV.Maybe
-- >>> :set -XScopedTypeVariables
#endif

-- | Empty set.
--
-- >>> empty :: SSet Integer
-- {} :: {SInteger}
empty :: forall a. HasKind a => SSet a
empty = SBV $ SVal k $ Left $ CV k $ CSet $ RegularSet Set.empty
  where k = KSet $ kindOf (Proxy @a)

-- | Full set.
--
-- >>> full :: SSet Integer
-- U :: {SInteger}
--
-- Note that the universal set over a type is represented by the letter @U@.
--
-- The universal set, and more generally the complement of a set, cannot be sent to the solver if the
-- elements contain characters or rationals: The solver represents these with types that have more
-- values (strings and reals respectively), and the complement would contain those as well. Such sets
-- can still be used in concrete computations: Membership in @full@ is true, for instance. See 'complement'.
full :: forall a. HasKind a => SSet a
full = SBV $ SVal k $ Left $ CV k $ CSet $ ComplementSet Set.empty
  where k = KSet $ kindOf (Proxy @a)

-- | Synonym for 'full'.
universal :: forall a. HasKind a => SSet a
universal = full

-- | Singleton list.
--
-- >>> singleton 2 :: SSet Integer
-- {2} :: {SInteger}
singleton :: forall a. (Ord a, SymVal a) => SBV a -> SSet a
singleton = (`insert` (empty :: SSet a))

-- | Conversion from a list.
--
-- >>> fromList ([] :: [Integer])
-- {} :: {SInteger}
-- >>> fromList [1,2,3]
-- {1,2,3} :: {SInteger}
-- >>> fromList [5,5,5,12,12,3]
-- {3,5,12} :: {SInteger}
--
-- For floats, the two zeros are the same element and @NaN@ is never an element, as in "Data.Set":
--
-- >>> fromList [0, -0, 0/0, 1 :: Float]
-- {0.0,1.0} :: {SFloat}
fromList :: forall a. (Ord a, SymVal a) => [a] -> SSet a
fromList xs = SBV $ SVal k $ Left $ CV k $ CSet $ RegularSet $ canonicalSetElements ek $ Set.fromList $ map toCV xs
  where ek = kindOf (Proxy @a)
        k  = KSet ek

        -- We do not go through a Haskell set of the elements: That does not work as a set if there is a NaN in the list
        toCV x = case unSBV (literal x) of
                   SVal _ (Left cv) -> cvVal cv
                   _                -> error "Data.SBV.Set.fromList: Impossible happened, literal is not a constant"

-- | Can we compute with constant sets of this element type in Haskell? We can, if equality of the elements is the same
-- for Haskell and the solver. That is not the case for floats in general. But a set of floats only has values for which
-- it is: There is one zero in it, and no @NaN@. See 'floatElement'.
canFold :: Kind -> Bool
canFold k = eqCheckIsObjectEq k || isSomeKindOfFloat k

-- | Sets follow "Data.Set" when the elements are floats: The two zeros are the same element, and @NaN@ is never
-- an element. (In Haskell, a set does not work as a set anymore once a @NaN@ is inserted. For us, inserting it does nothing.)
-- The solver tells the zeros apart and has @NaN@ as a value, so we never let it see those as elements: Given an element,
-- we return whether it is @NaN@, and the value that stands for it in a set otherwise, which only differs for the
-- negative zero. For element types other than floats, there is nothing to do.
floatElement :: forall a. SymVal a => SBV a -> Maybe (SBool, SBV a)
floatElement se
  | not (isSomeKindOfFloat k)
  = Nothing
  | SVal _ (Left cv) <- unSBV se
  = Just $ case canonicalSetElement k (cvVal cv) of
             Nothing -> (sTrue,  se)
             Just v  -> (sFalse, SBV $ SVal k $ Left $ CV k v)
  | True
  = Just (is FP_IsNaN, ite (is FP_IsZero) zero se)
  where k    = kindOf (Proxy @a)
        zero = SBV $ SVal k $ Left $ mkConstCV k (0 :: Integer)
        is o = SBV $ SVal KBool $ Right $ cache $ \st -> do sv <- sbvToSV st se
                                                            newExpr st KBool $ SBVApp (IEEEFP o) [sv]

-- | Is this the constant empty set? We can compute with it at any element type: There are no elements to compare.
isE :: (Ord a, SymVal a) => SSet a -> Bool
isE s | Just (RegularSet rs) <- unliteral s = Set.null rs
      | True                                = False

-- | Is this the constant full set? As with 'isE', we can compute with it at any element type.
isU :: (Ord a, SymVal a) => SSet a -> Bool
isU s | Just (ComplementSet cs) <- unliteral s = Set.null cs
      | True                                   = False

-- | Is this set empty, if we can tell without comparing any elements?
knownEmpty :: (Ord a, SymVal a) => SSet a -> Maybe Bool
knownEmpty s
  -- A constant set with elements is not empty, however its elements compare
  | Just (RegularSet rs) <- unliteral s = Just $ Set.null rs
  -- Neither is the full set: Every type has a value
  | isU s                               = Just False
  | True                                = Nothing

-- | Is this set full, if we can tell without comparing any elements?
knownFull :: (Ord a, SymVal a) => SSet a -> Maybe Bool
knownFull s
  -- A constant set that leaves elements out is not full, however its elements compare
  | Just (ComplementSet cs) <- unliteral s = Just $ Set.null cs
  -- Neither is the empty set: Every type has a value
  | isE s                                  = Just False
  | True                                   = Nothing

-- | Complement.
--
-- >>> empty .== complement (full :: SSet Integer)
-- True
--
-- Complementing twice gets us back the original set:
--
-- >>> prove $ \(s :: SSet Integer) -> complement (complement s) .== s
-- Q.E.D.
--
-- The complement of a constant set is computed directly. For a symbolic set whose elements contain
-- characters or rationals the complement is not supported, see 'full'.
--
-- For floats, the complement has no @NaN@ in it, as no set does:
--
-- >>> prove $ \x (s :: SSet Float) -> x `member` complement s .== (sNot (fpIsNaN x) .&& x `notMember` s)
-- Q.E.D.
complement :: forall a. (Ord a, SymVal a) => SSet a -> SSet a
complement ss
  -- Concrete sets are fine at any type: We know exactly what is in them. (If the result is sent to the solver for
  -- a type that it has more values of, it is rejected then.)
  | Just (RegularSet rs)    <- unliteral ss, ok rs = literal $ ComplementSet rs
  | Just (ComplementSet cs) <- unliteral ss, ok cs = literal $ RegularSet cs
  | any (`elem` expandKinds k) [KChar, KRational]
  = error $ unlines [ "*** Data.SBV: Set.complement is not available for the type " ++ show k
                    , "***"
                    , "*** See: https://github.com/LeventErkok/sbv/issues/601 for a discussion"
                    , "*** on why SBV does not support this operation at this type."
                    , "***"
                    , "*** Alternative: For characters, use sets of strings instead, though the"
                    , "*** match isn't perfect. If you run into this issue, please comment on the"
                    , "*** above ticket for possible improvements."
                    ]
  | True
  = SBV $ SVal k $ Right $ cache r
  where ek = kindOf (Proxy @a)
        k  = KSet ek

        -- If there are no elements, then how they compare does not matter
        ok es = Set.null es || canFold ek

        -- For floats, the solver's complement has the values that are never in a set, take them out
        r st = do svs <- sbvToSV st ss
                  c   <- newExpr st k $ SBVApp (SetOp SetComplement) [svs]
                  let remove cur e = do sve <- sbvToSV st (SBV (SVal ek (Left (CV ek e))) :: SBV a)
                                        newExpr st k $ SBVApp (SetOp SetDelete) [sve, cur]
                  foldM remove c (setNonElements ek)

-- | Insert an element into a set.
--
-- Insertion is order independent:
--
-- >>> prove $ \x y (s :: SSet Integer) -> x `insert` (y `insert` s) .== y `insert` (x `insert` s)
-- Q.E.D.
--
-- Deletion after insertion is not necessarily identity:
--
-- >>> prove $ \x (s :: SSet Integer) -> x `delete` (x `insert` s) .== s
-- Falsifiable. Counterexample:
--   s0 =   2 :: Integer
--   s1 = {2} :: {Integer}
--
-- But the above is true if the element isn't in the set to start with:
--
-- >>> prove $ \x (s :: SSet Integer) -> x `notMember` s .=> x `delete` (x `insert` s) .== s
-- Q.E.D.
--
-- Insertion into a full set does nothing:
--
-- >>> prove $ \x -> insert x full .== (full :: SSet Integer)
-- Q.E.D.
--
-- For floats, the two zeros are the same element, and inserting @NaN@ does nothing:
--
-- >>> prove $ \(s :: SSet Float) -> (-0) `member` (0 `insert` s)
-- Q.E.D.
-- >>> prove $ \x (s :: SSet Float) -> x `member` (x `insert` s) .== sNot (fpIsNaN x)
-- Q.E.D.
insert :: forall a. (Ord a, SymVal a) => SBV a -> SSet a -> SSet a
insert elt ss
  | Just (nanElt, e) <- floatElement elt = ite nanElt ss (ins e)
  | True                                = ins elt
  where ins = insertElement ss

-- | Insert an element into a set, where the element is one that a set can have. See 'floatElement'.
insertElement :: forall a. (Ord a, SymVal a) => SSet a -> SBV a -> SSet a
insertElement ss se
  -- Case 0: Inserting into the full set does nothing, and inserting a constant into the empty set needs no comparisons
  | isU ss
  = ss
  | Just e <- unliteral se, isE ss
  = literal $ RegularSet $ Set.singleton e

  -- Case 1: Constant regular set, just add it:
  | canFold ka, Just e <- unliteral se, Just (RegularSet rs) <- unliteral ss
  = literal $ RegularSet $ e `Set.insert` rs

  -- Case 2: Constant complement set, with element in the complement, just remove it:
  | canFold ka, Just e <- unliteral se, Just (ComplementSet cs) <- unliteral ss, e `Set.member` cs
  = literal $ ComplementSet $ e `Set.delete` cs

  -- Case 3: Constant complement set, with element not in the complement. It's already there:
  | canFold ka, Just _ <- unliteral se, Just ComplementSet{} <- unliteral ss
  = ss

  -- Otherwise, go symbolic
  | True
  = SBV $ SVal k $ Right $ cache r
  where ka = kindOf (Proxy @a)
        k  = KSet ka

        r st = do svs <- sbvToSV st ss
                  sve <- sbvToSV st se
                  newExpr st k $ SBVApp (SetOp SetInsert) [sve, svs]

-- | Delete an element from a set.
--
-- Deletion is order independent:
--
-- >>> prove $ \x y (s :: SSet Integer) -> x `delete` (y `delete` s) .== y `delete` (x `delete` s)
-- Q.E.D.
--
-- Insertion after deletion is not necessarily identity:
--
-- >>> prove $ \x (s :: SSet Integer) -> x `insert` (x `delete` s) .== s
-- Falsifiable. Counterexample:
--   s0 =  2 :: Integer
--   s1 = {} :: {Integer}
--
-- But the above is true if the element is in the set to start with:
--
-- >>> prove $ \x (s :: SSet Integer) -> x `member` s .=> x `insert` (x `delete` s) .== s
-- Q.E.D.
--
-- Deletion from an empty set does nothing:
--
-- >>> prove $ \x -> delete x empty .== (empty :: SSet Integer)
-- Q.E.D.
delete :: forall a. (Ord a, SymVal a) => SBV a -> SSet a -> SSet a
delete elt ss
  | Just (nanElt, e) <- floatElement elt = ite nanElt ss (del e)
  | True                                = del elt
  where del = deleteElement ss

-- | Delete an element from a set, where the element is one that a set can have. See 'floatElement'.
deleteElement :: forall a. (Ord a, SymVal a) => SSet a -> SBV a -> SSet a
deleteElement ss se
  -- Case 0: Deleting from the empty set does nothing, and deleting a constant from the full set needs no comparisons
  | isE ss
  = ss
  | Just e <- unliteral se, isU ss
  = literal $ ComplementSet $ Set.singleton e

  -- Case 1: Constant regular set, just remove it:
  | canFold ka, Just e <- unliteral se, Just (RegularSet rs) <- unliteral ss
  = literal $ RegularSet $ e `Set.delete` rs

  -- Case 2: Constant complement set, with element missing in the complement, just add it:
  | canFold ka, Just e <- unliteral se, Just (ComplementSet cs) <- unliteral ss, e `Set.notMember` cs
  = literal $ ComplementSet $ e `Set.insert` cs

  -- Case 3: Constant complement set, with element in the complement. It's already missing:
  | canFold ka, Just _ <- unliteral se, Just ComplementSet{} <- unliteral ss
  = ss

  -- Otherwise, go symbolic
  | True
  = SBV $ SVal k $ Right $ cache r
  where ka = kindOf (Proxy @a)
        k  = KSet ka

        r st = do svs <- sbvToSV st ss
                  sve <- sbvToSV st se
                  newExpr st k $ SBVApp (SetOp SetDelete) [sve, svs]

-- | Test for membership.
--
-- >>> prove $ \x -> x `member` singleton (x :: SInteger)
-- Q.E.D.
--
-- >>> prove $ \x (s :: SSet Integer) -> x `member` (x `insert` s)
-- Q.E.D.
--
-- >>> prove $ \x -> x `member` (full :: SSet Integer)
-- Q.E.D.
--
-- For floats, the two zeros are the same element, and @NaN@ is never an element:
--
-- >>> prove $ \(s :: SSet Float) -> 0 `member` s .== (-0) `member` s
-- Q.E.D.
-- >>> prove $ \x -> x `member` (full :: SSet Float) .== sNot (fpIsNaN x)
-- Q.E.D.
member :: forall a. (Ord a, SymVal a) => SBV a -> SSet a -> SBool
member elt ss
  | Just (nanElt, e) <- floatElement elt = sNot nanElt .&& mem e
  | True                                = mem elt
  where mem = memberElement ss

-- | Test for membership, where the element is one that a set can have. See 'floatElement'.
memberElement :: forall a. (Ord a, SymVal a) => SSet a -> SBV a -> SBool
memberElement ss se
  -- Case 0: Nothing is in the empty set, and everything is in the full one. No need to look at the element.
  | isE ss
  = sFalse
  | isU ss
  = sTrue

  -- Case 1: Constant regular set, just check:
  | canFold ka, Just e <- unliteral se, Just (RegularSet rs) <- unliteral ss
  = literal $ e `Set.member` rs

  -- Case 2: Constant complement set, check for non-member
  | canFold ka, Just e <- unliteral se, Just (ComplementSet cs) <- unliteral ss
  = literal $ e `Set.notMember` cs

  -- Otherwise, go symbolic
  | True
  = SBV $ SVal KBool $ Right $ cache r
  where r st = do svs <- sbvToSV st ss
                  sve <- sbvToSV st se
                  newExpr st KBool $ SBVApp (SetOp SetMember) [sve, svs]

        ka = kindOf (Proxy @a)

-- | Test for non-membership.
--
-- >>> prove $ \x -> x `notMember` observe "set" (singleton (x :: SInteger))
-- Falsifiable. Counterexample:
--   s0  =   0 :: Integer
--   set = {0} :: {Integer}
--
-- >>> prove $ \x (s :: SSet Integer) -> x `notMember` (x `delete` s)
-- Q.E.D.
--
-- >>> prove $ \x -> x `notMember` (empty :: SSet Integer)
-- Q.E.D.
notMember :: (Ord a, SymVal a) => SBV a -> SSet a -> SBool
notMember se ss = sNot $ member se ss

-- | Is this the empty set?
--
-- >>> null (empty :: SSet Integer)
-- True
--
-- >>> prove $ \x -> null (x `delete` singleton (x :: SInteger))
-- Q.E.D.
--
-- >>> null (full :: SSet Integer)
-- False
null :: (Ord a, SymVal a, HasKind a) => SSet a -> SBool
null ss
  | Just b <- knownEmpty ss = literal b
  | True                    = ss .== empty

-- | Synonym for 'Data.SBV.Set.null'.
isEmpty :: (Ord a, SymVal a, HasKind a) => SSet a -> SBool
isEmpty = null

-- | Is this the full set?
--
-- >>> isFull (empty :: SSet Integer)
-- False
--
-- >>> prove $ \x -> isFull (observe "set" (x `delete` (full :: SSet Integer)))
-- Falsifiable. Counterexample:
--   s0  =       0 :: Integer
--   set = U - {0} :: {Integer}
--
-- >>> isFull (full :: SSet Integer)
-- True
isFull :: (Ord a, SymVal a, HasKind a) => SSet a -> SBool
isFull ss
  | Just b <- knownFull ss = literal b
  | True                   = ss .== full

-- | Synonym for 'Data.SBV.Set.isFull'.
isUniversal :: (Ord a, SymVal a, HasKind a) => SSet a -> SBool
isUniversal = isFull

-- | Subset test.
--
-- >>> prove $ empty `isSubsetOf` (full :: SSet Integer)
-- Q.E.D.
--
-- >>> prove $ \x (s :: SSet Integer) -> s `isSubsetOf` (x `insert` s)
-- Q.E.D.
--
-- >>> prove $ \x (s :: SSet Integer) -> (x `delete` s) `isSubsetOf` s
-- Q.E.D.
isSubsetOf :: forall a. (Ord a, SymVal a) => SSet a -> SSet a -> SBool
isSubsetOf sa sb
  -- Case 0: The empty set is a subset of everything, and everything is a subset of the full set
  | isE sa || isU sb
  = sTrue

  -- Case 0, the other way around: Only the empty set is a subset of the empty set, and only
  -- the full set has the full set as a subset. We only answer if we can tell right away: Otherwise
  -- we would have to compare sets, which is not supported at every type that subset is.
  | isE sb, Just b <- knownEmpty sa
  = literal b

  | isU sa, Just b <- knownFull sb
  = literal b

  -- Case 1: Constant regular sets, just check:
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (RegularSet b) <- unliteral sb
  = literal $ a `Set.isSubsetOf` b

  -- Case 2: Constant complement sets, check in the reverse direction:
  | canFold ka, Just (ComplementSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ b `Set.isSubsetOf` a

  -- Case 3: Constant regular set and a complement set, check they're disjoint. (Note that we don't
  -- handle the reverse case, as that depends on whether the element type is finite.)
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ a `Set.disjoint` b

  -- Otherwise, go symbolic
  | True
  = SBV $ SVal KBool $ Right $ cache r
  where r st = do sva <- sbvToSV st sa
                  svb <- sbvToSV st sb
                  newExpr st KBool $ SBVApp (SetOp SetSubset) [sva, svb]

        ka = kindOf (Proxy @a)

-- | Proper subset test.
--
-- >>> prove $ empty `isProperSubsetOf` (full :: SSet Integer)
-- Q.E.D.
--
-- >>> prove $ \x (s :: SSet Integer) -> s `isProperSubsetOf` (x `insert` s)
-- Falsifiable. Counterexample:
--   s0 = 2 :: Integer
--   s1 = U :: {Integer}
--
-- >>> prove $ \x (s :: SSet Integer) -> x `notMember` s .=> s `isProperSubsetOf` (x `insert` s)
-- Q.E.D.
--
-- >>> prove $ \x (s :: SSet Integer) -> (x `delete` s) `isProperSubsetOf` s
-- Falsifiable. Counterexample:
--   s0 =         2 :: Integer
--   s1 = U - {2,3} :: {Integer}
--
-- >>> prove $ \x (s :: SSet Integer) -> x `member` s .=> (x `delete` s) `isProperSubsetOf` s
-- Q.E.D.
isProperSubsetOf :: (Ord a, SymVal a) => SSet a -> SSet a -> SBool
isProperSubsetOf a b
  -- If one of them is empty or full, and we can tell right away, we need not compare any elements
  | isE b || isU a                 = sFalse
  | isE a, Just e <- knownEmpty b  = literal $ not e
  | isU b, Just f <- knownFull  a  = literal $ not f
  | True                           = a `isSubsetOf` b .&& a ./= b

-- | Disjoint test.
--
-- >>> disjoint (fromList [2,4,6])   (fromList [1,3])
-- True
-- >>> disjoint (fromList [2,4,6,8]) (fromList [2,3,5,7])
-- False
-- >>> disjoint (fromList [1,2])     (fromList [1,2,3,4])
-- False
-- >>> prove $ \(s :: SSet Integer) -> s `disjoint` complement s
-- Q.E.D.
-- >>> allSat $ \(s :: SSet Integer) -> s `disjoint` s
-- Solution #1:
--   s0 = {} :: {Integer}
-- This is the only solution.
--
-- The last example is particularly interesting: The empty set is the
-- only set where `disjoint` is not reflexive!
--
-- Note that disjointness of a set from its complement is guaranteed
-- by the fact that all types are inhabited; an implicit assumption
-- we have in classic logic which is also enjoyed by Haskell due to
-- the presence of bottom!
disjoint :: (Ord a, SymVal a) => SSet a -> SSet a -> SBool
disjoint a b = null (a `intersection` b)

-- | Union.
--
-- >>> union (fromList [1..10]) (fromList [5..15]) .== (fromList [1..15] :: SSet Integer)
-- True
-- >>> prove $ \(a :: SSet Integer) b -> a `union` b .== b `union` a
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) b c -> a `union` (b `union` c) .== (a `union` b) `union` c
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `union` full .== full
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `union` empty .== a
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `union` complement a .== full
-- Q.E.D.
union :: forall a. (Ord a, SymVal a) => SSet a -> SSet a -> SSet a
union sa sb
  -- Case 0: One of them is empty or full
  | isE sa = sb
  | isE sb = sa
  | isU sa = sa
  | isU sb = sb

  -- Case 1: Constant regular sets, just compute
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (RegularSet b) <- unliteral sb
  = literal $ RegularSet $ a `Set.union` b

  -- Case 2: Constant complement sets, complement the intersection:
  | canFold ka, Just (ComplementSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ ComplementSet $ a `Set.intersection` b

  -- Case 3: Constant regular and complement sets, complement the difference:
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ ComplementSet $ b `Set.difference` a
  | canFold ka, Just (ComplementSet a) <- unliteral sa, Just (RegularSet b) <- unliteral sb
  = literal $ ComplementSet $ a `Set.difference` b

  -- Otherwise, go symbolic
  | True
  = SBV $ SVal k $ Right $ cache r
  where k = kindOf sa
        r st = do sva <- sbvToSV st sa
                  svb <- sbvToSV st sb
                  newExpr st k $ SBVApp (SetOp SetUnion) [sva, svb]

        ka = kindOf (Proxy @a)

-- | Unions. Equivalent to @'foldr' 'union' 'empty'@.
--
-- >>> prove $ unions [] .== (empty :: SSet Integer)
-- Q.E.D.
unions :: (Ord a, SymVal a) => [SSet a] -> SSet a
unions = foldr union empty

-- | Intersection.
--
-- >>> intersection (fromList [1..10]) (fromList [5..15]) .== (fromList [5..10] :: SSet Integer)
-- True
-- >>> prove $ \(a :: SSet Integer) b -> a `intersection` b .== b `intersection` a
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) b c -> a `intersection` (b `intersection` c) .== (a `intersection` b) `intersection` c
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `intersection` full .== a
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `intersection` empty .== empty
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `intersection` complement a .== empty
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) b -> a `disjoint` b .=> a `intersection` b .== empty
-- Q.E.D.
intersection :: forall a. (Ord a, SymVal a) => SSet a -> SSet a -> SSet a
intersection sa sb
  -- Case 0: One of them is empty or full
  | isE sa = sa
  | isE sb = sb
  | isU sa = sb
  | isU sb = sa

  -- Case 1: Constant regular sets, just compute
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (RegularSet b) <- unliteral sb
  = literal $ RegularSet $ a `Set.intersection` b

  -- Case 2: Constant complement sets, complement the union:
  | canFold ka, Just (ComplementSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ ComplementSet $ a `Set.union` b

  -- Case 3: Constant regular and complement sets, remove the complement from the regular one:
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ RegularSet $ a `Set.difference` b
  | canFold ka, Just (ComplementSet a) <- unliteral sa, Just (RegularSet b) <- unliteral sb
  = literal $ RegularSet $ b `Set.difference` a

  -- Otherwise, go symbolic
  | True
  = SBV $ SVal k $ Right $ cache r
  where k = kindOf sa
        r st = do sva <- sbvToSV st sa
                  svb <- sbvToSV st sb
                  newExpr st k $ SBVApp (SetOp SetIntersect) [sva, svb]

        ka = kindOf (Proxy @a)

-- | Intersections. Equivalent to @'foldr' 'intersection' 'full'@. Note that
-- Haskell's 'Data.Set' does not support this operation as it does not have a
-- way of representing universal sets.
--
-- >>> prove $ intersections [] .== (full :: SSet Integer)
-- Q.E.D.
intersections :: (Ord a, SymVal a) => [SSet a] -> SSet a
intersections = foldr intersection full

-- | Difference.
--
-- >>> prove $ \(a :: SSet Integer) -> empty `difference` a .== empty
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `difference` empty .== a
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> full `difference` a .== complement a
-- Q.E.D.
-- >>> prove $ \(a :: SSet Integer) -> a `difference` a .== empty
-- Q.E.D.
difference :: forall a. (Ord a, SymVal a) => SSet a -> SSet a -> SSet a
difference sa sb
  -- Case 0: One of them is empty or full
  | isE sa = sa
  | isE sb = sa
  | isU sb = literal $ RegularSet Set.empty
  | isU sa = complement sb

  -- Case 1: Constant regular sets, just compute
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (RegularSet b) <- unliteral sb
  = literal $ RegularSet $ a `Set.difference` b

  -- Other constant cases, using: a `difference` b = a `intersection` complement b
  | canFold ka, Just (RegularSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ RegularSet $ a `Set.intersection` b
  | canFold ka, Just (ComplementSet a) <- unliteral sa, Just (RegularSet b) <- unliteral sb
  = literal $ ComplementSet $ a `Set.union` b
  | canFold ka, Just (ComplementSet a) <- unliteral sa, Just (ComplementSet b) <- unliteral sb
  = literal $ RegularSet $ b `Set.difference` a

  -- Otherwise, go symbolic
  | True
  = SBV $ SVal k $ Right $ cache r
  where k = kindOf sa
        r st = do sva <- sbvToSV st sa
                  svb <- sbvToSV st sb
                  newExpr st k $ SBVApp (SetOp SetDifference) [sva, svb]

        ka = kindOf (Proxy @a)

-- | Synonym for 'Data.SBV.Set.difference'.
infix 5 \\  -- This comment avoids CPP to eat up the trailing backspace in this line  Do not remove!
(\\) :: (Ord a, SymVal a) => SSet a -> SSet a -> SSet a
(\\) = difference

{- $setEquality
We can compare sets for equality:

>>> empty .== (empty :: SSet Integer)
True
>>> full .== (full :: SSet Integer)
True
>>> full ./= (full :: SSet Integer)
False
>>> sat $ \(x::SSet (Maybe Integer)) y z -> distinct [x, y, z]
Satisfiable. Model:
  s0 = {Just 3} :: {Maybe Integer}
  s1 =       {} :: {Maybe Integer}
  s2 =        U :: {Maybe Integer}

However, if we compare two sets that are constructed as regular or in the complement
form, we have to use a proof to establish equality:

>>> prove $ full .== (empty :: SSet Integer)
Falsifiable

The reason for this is that there is no way in Haskell to compare an infinite
set to any other set, as infinite sets are not representable at all! So, we have
to delay the judgment to the SMT solver. If you try to constant fold, you
will get:

>>> full .== (empty :: SSet Integer)
<symbolic> :: SBool

indicating that the result is a symbolic value that needs a decision
procedure to be determined!
-}
