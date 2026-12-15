-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.SMT.Rational
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- SMT encodings for linear rational arithmetic and polynomial equalities.
-----------------------------------------------------------------------------

{-# LANGUAGE OverloadedStrings #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.SMT.Rational (rationalRoot, scaleRationals) where

import Control.Applicative ((<|>))
import Control.Monad (guard)
import qualified Data.Foldable as F
import qualified Data.Map.Strict as M
import Data.Maybe (isJust, isNothing)
import Data.Ratio (denominator, numerator)

import Data.Text (Text)
import qualified Data.Text as T

import Data.SBV.Core.Data
import Data.SBV.SMT.SMTLibNames (sbvHiddenName)
import Data.SBV.Utils.Lib (showText)

-- Coefficients in ascending degree. A constant has no variable.
type Polynomial = (Maybe SV, [Rational])

-- | If lhs = rhs gives an integer polynomial of degree at least two in v
-- after clearing denominators, return v and the absolute leading coefficient.
-- By the rational root theorem the denominator of v must divide that coefficient.
rationalRoot :: [(SV, CV)] -> [(SV, SBVExpr)] -> SV -> SV -> Maybe (SV, Integer)
rationalRoot consts assignments = root
  where root lhs rhs = do
          (Just v, cs) <- combine add (at polys lhs) (neg <$> at polys rhs)
          a : _ : _ : _ <- pure (reverse cs)
          let d = foldr (lcm . denominator) 1 cs
              k = abs (numerator a) * (d `div` denominator a)
          guard (k < limit)
          pure (v, k)

        -- Share one pass per batch. An input, accessor result or term from
        -- an earlier batch can serve as the single variable. Keep failed
        -- expansions in the map so a product involving two variables cannot
        -- be mistaken for a fresh variable on the next multiplication.
        polys = F.foldl' step initial assignments
        initial = M.fromList [(s, polynomial Nothing [q]) | (s, CV KRational (CRational q)) <- consts]
        at m x = M.findWithDefault (Just (Just x, [0,1])) x m

        step m (s, SBVApp op args)
          | isRational s = case (op, args) of
              (UNeg,  [x])   -> save (neg <$> at m x)
              (Plus,  [x,y]) -> save (combine add (at m x) (at m y))
              (Minus, [x,y]) -> save (combine add (at m x) (neg <$> at m y))
              (Times, [x,y]) -> save (combine mul (at m x) (at m y))
              _              -> m
          | True = m
          where save p = M.insert s p m

        neg (v, cs) = (v, map negate cs)
        combine f p q = do
          (v, xs) <- p
          (w, ys) <- q
          guard (isNothing v || isNothing w || v == w)
          polynomial (v <|> w) (f xs ys)

        add [] ys         = ys
        add xs []         = xs
        add (x:xs) (y:ys) = x+y : add xs ys

        mul []     _  = []
        mul (x:xs) ys = add (map (x*) ys) (0 : mul xs ys)

        -- Bound the work even for repeated squaring. Normalize at every
        -- step, including the subtraction of the two sides of an equation.
        polynomial :: Maybe SV -> [Rational] -> Maybe Polynomial
        polynomial v xs = do
          let cs = reverse (dropWhile (== 0) (reverse xs))
          guard (length cs <= 9 && all small cs)
          pure (if length cs < 2 then Nothing else v, cs)

        small q = abs (numerator q) < limit && denominator q < limit
        limit = 2^(256 :: Int) :: Integer

-- | Any finite tuple of rational inputs admits one positive denominator D
-- (take the lcm of their denominators). Conversely, any integer numerators
-- and positive D give rational inputs. Only the original Real values are
-- SBV inputs. The auxiliary integers are private to the SMT script.
--
-- A scaled term (a,b) denotes a/(b*D), where a is an SMT integer expression
-- and b a positive integer constant. Addition and comparisons clear b by
-- taking an lcm. Comparisons can then cancel D, even under negation.
-- Keep ordinary Real definitions for model reads and for operations such
-- as rounding that use the actual value. Return the private declarations
-- and definitions for the original inputs and comparisons.
scaleRationals :: Solver -> [SV] -> [(SV, CV)] -> [(SV, SBVExpr)] -> ([Text], M.Map SV Text)
scaleRationals backend inputs consts assignments
  | not (null variables), all (\s -> isRational s || isBoolean s) inputs
  , all eligible assignments, supported, not (M.null comparisons)
  = (header ++ map declare variables ++ reverse helpers, M.union values comparisons)
  | True = ([], M.empty)
  where variables = filter isRational inputs
        literals  = M.fromList [(s,q) | (s, CV KRational (CRational q)) <- consts]

        -- Any remaining Real comparison or floor can expose a quotient
        -- of symbolic integers. On cvc5 this can turn a quick linear
        -- check into a nonlinear search that overruns the time limit.
        -- Z3 benefits from scaling even alongside rounding.
        supported = case backend of
          Z3   -> True
          CVC5 -> all fullyScaled assignments
          _    -> False

        fullyScaled (_, SBVApp (KindCast KRational KUnbounded) _) = False
        fullyScaled (s, SBVApp op args)
          | isJust (comparison op), any isRational args = M.member s comparisons
          | True = True

        -- Allow the integer operations used in rounding, including the
        -- conversion of floor(x) back to a rational. A separate symbolic
        -- integer input would introduce products of that input with D.
        eligible (_, SBVApp op args) = case op of
          Times                         -> any (`M.member` literals) args
          Quot | [_,y] <- args          -> isJust (reciprocal y)
          KindCast KRational KUnbounded -> True
          Divides{}                     -> True
          _ -> op `elem` [Plus, Minus, UNeg, RationalConstructor, Ite, Not, And, Or, Implies]
            || isJust (comparison op)

        reciprocal y = do q <- M.lookup y literals
                          guard (q /= 0)
                          pure (recip q)

        hidden s = "|" <> T.pack (sbvHiddenName s) <> "|"
        raw = hidden "rat.raw"
        den = hidden "rat.den"
        num s = hidden ("rat.num." ++ show s)
        header = ["(declare-fun " <> raw <> " () Int)"
                 ,"(define-fun " <> den <> " () Int (ite (> " <> raw <> " 0) " <> raw <> " 1))"]
        declare s = "(declare-fun " <> num s <> " () Int)"
        values = M.fromList [(s, "(/ (to_real " <> num s <> ") (to_real " <> den <> "))") | s <- variables]

        initial = M.union (M.map (\q -> (mul (numerator q) den, denominator q)) literals)
                          (M.fromList [(s, (num s, 1)) | s <- variables])
        (_, helpers, comparisons) = F.foldl' step (initial, [], M.empty) assignments
        step acc@(terms, defs, cmps) (s, e@(SBVApp op args))
          | isRational s, Just (a,b) <- form terms e, b < 2^(256 :: Int)
          = let def = "(define-fun " <> num s <> " () Int " <> a <> ")"
            in (M.insert s (num s, b) terms, def : defs, cmps)
          | [x,y] <- args, Just rel <- comparison op
          , Just l <- M.lookup x terms, Just r <- M.lookup y terms
          = (terms, defs, M.insert s (fst (common rel l r)) cmps)
          | True = acc

        comparison :: Op -> Maybe Text
        comparison op = lookup op [(Equal True,"="), (Equal False,"="), (NotEqual,"distinct"),
                                   (LessThan,"<"), (LessEq,"<="), (GreaterThan,">"), (GreaterEq,">=")]

        form m (SBVApp UNeg [x]) = factor (-1) <$> M.lookup x m
        form m (SBVApp op [x,y]) = do
          l <- M.lookup x m
          r <- M.lookup y m
          case op of
            Plus  -> Just (common "+" l r)
            Minus -> Just (common "-" l r)
            Times | Just q <- M.lookup x literals -> Just (factor q r)
                  | Just q <- M.lookup y literals -> Just (factor q l)
            Quot  | Just q <- reciprocal y        -> Just (factor q l)
            _ -> Nothing
        form _ _ = Nothing

        factor q (a,b) = (mul (numerator q) a, denominator q * b)
        common op (a,b) (c,d) = (app op (mul (k `div` b) a) (mul (k `div` d) c), k)
          where k = lcm b d

        app op x y = "(" <> op <> " " <> x <> " " <> y <> ")"
        mul 0 _ = "0"
        mul 1 x = x
        mul n x | n < 0 = "(- " <> mul (-n) x <> ")"
                | True  = app "*" (showText n) x
