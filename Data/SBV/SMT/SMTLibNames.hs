-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.SMT.SMTLibNames
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- SMTLib Reserved names
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.SMT.SMTLibNames (isReserved, isTheorySymbol, isSBVInternalName, sbvPrefix, sbvHiddenPrefix, hasSBVPrefix, sbvName, sbvHiddenName) where

import Data.Char (isDigit)
import Data.List (isPrefixOf)
import qualified Data.Set as Set

-- | SMT-LIB symbols are case sensitive. Include the lowercase spellings
-- historically reserved by SBV as well as the built-in sort names.
smtLibReservedNames :: [String]
smtLibReservedNames = [ "Int", "Real", "List", "Array", "Bool", "FP", "FloatingPoint", "String"
                      , "int", "real", "list", "array", "bool", "fp", "floatingpoint", "string"
                      , "binary", "decimal", "hexadecimal", "numeral", "char"
                      , "true", "false", "Seq", "Set", "RegLan", "BitVec", "RoundingMode", "Float16", "Float32", "Float64", "Float128"
                      , "!", "_", "as", "BINARY", "DECIMAL", "exists", "HEXADECIMAL", "forall", "let", "NUMERAL", "par", "STRING", "CHAR"
                      , "assert", "check-sat", "check-sat-assuming", "declare-const", "declare-fun", "declare-sort", "define-fun", "define-fun-rec"
                      , "define-sort", "echo", "exit", "get-assertions", "get-assignment", "get-info", "get-model", "get-option", "get-proof", "get-unsat-assumptions"
                      , "get-unsat-core", "get-value", "pop", "push", "reset", "reset-assertions", "set-info", "set-logic", "set-option", "match"
                      --
                      -- The following are most likely Z3 specific
                      , "interval", "assert-soft"
                      ] ++ ["SBVTuple" ++ show n | n <- [0 .. 8 :: Int]]

-- | Quoting a symbol does not distinguish it from the same unquoted name.
isReserved :: String -> Bool
isReserved nm = unBar nm `elem` smtLibReservedNames

-- | A declaration can shadow a built-in when SBV changes the logic to ALL.
-- Check user function and constant names independently of the chosen logic.
-- Labels, observables and external C functions do not declare SMT functions.
isTheorySymbol :: String -> Bool
isTheorySymbol nm = unBar nm `Set.member` symbols
  where symbols = Set.fromList $ concatMap words
          [ "not => and or xor = distinct ite"
          , "+ - * / div mod abs <= < >= > to_real to_int is_int divisible"
          , "select store const"
          , "concat extract bvnot bvneg bvand bvor bvxor bvnand bvnor bvxnor bvcomp"
          , "bvadd bvsub bvmul bvudiv bvsdiv bvurem bvsrem bvsmod bvshl bvlshr bvashr"
          , "bvult bvule bvugt bvuge bvslt bvsle bvsgt bvsge repeat zero_extend sign_extend rotate_left rotate_right"
          , "bv2nat bv2int int2bv ubv_to_int sbv_to_int int_to_bv bvnego bvuaddo bvsaddo bvumulo bvsmulo bvsdivo bvusubo bvssubo"
          , "str.++ str.len str.< str.<= str.at str.substr str.prefixof str.suffixof str.contains str.indexof"
          , "str.replace str.replace_all str.replace_re str.replace_re_all str.is_digit str.to_code str.from_code"
          , "str.to_int str.from_int str.to_re str.in_re re.none re.all re.allchar re.++ re.union re.inter re.*"
          , "re.+ re.opt re.range re.comp re.diff re.^ re.loop"
          , "seq.empty seq.unit seq.++ seq.len seq.extract seq.at seq.nth seq.contains seq.prefixof seq.suffixof seq.indexof seq.replace"
          , "roundNearestTiesToEven roundNearestTiesToAway roundTowardPositive roundTowardNegative roundTowardZero RNE RNA RTP RTN RTZ"
          , "+oo -oo +zero -zero NaN fp.abs fp.neg fp.add fp.sub fp.mul fp.div fp.fma fp.sqrt fp.rem fp.roundToIntegral fp.min fp.max"
          , "fp.leq fp.lt fp.geq fp.gt fp.eq fp.isNormal fp.isSubnormal fp.isZero fp.isInfinite fp.isNaN fp.isNegative fp.isPositive"
          , "to_fp to_fp_unsigned fp.to_ubv fp.to_sbv fp.to_real fp.to_ieee_bv"
          ]

-- | Does this name coincide with the names SBV generates for the variables it creates? These are of the
-- form @s12@ for top-level values, @l3_s12@ for values at a nested level (i.e., variables bound by quantifiers,
-- parameters of functions, and let-bound values in their bodies), and @args12@ for parameters of top-level lambdas.
-- A user given name of this form would be captured by the binders SBV generates, changing the meaning
-- of the formula. Note that SMTLib considers @|x|@ and @x@ to be the same symbol, so we ignore the bars.
isSBVInternalName :: String -> Bool
isSBVInternalName nm = case unBar nm of
                         's' : r                     -> number r
                         'a' : 'r' : 'g' : 's' : r   -> number r
                         'l' : r | (l, '_' : 's' : n) <- span isDigit r -> number l && number n
                         _                           -> False
  where number r = not (null r) && all isDigit r

unBar :: String -> String
unBar ('|' : r@(_ : _)) | last r == '|' = init r
unBar r                                 = r

-- | Every name SBV itself gives to a function, an uninterpreted value, or a chosen value starts with this prefix. These live
-- in the same namespace as the names users pick, and two entities with the same name are the same symbol for the solver.
-- So, users are not allowed to pick a name with this prefix. See 'hasSBVPrefix'.
sbvPrefix :: String
sbvPrefix = "sbv."

-- | Names with this prefix are for values that are of no interest to the user: They are not shown in models.
sbvHiddenPrefix :: String
sbvHiddenPrefix = sbvPrefix ++ "internal."

-- | Is this a name that is reserved for SBV? Note that SMTLib considers @|x|@ and @x@ to be the same symbol, so we ignore the bars.
hasSBVPrefix :: String -> Bool
hasSBVPrefix nm = sbvPrefix `isPrefixOf` dropWhile (== '|') nm

-- | The name SBV uses for an entity it defines itself.
sbvName :: String -> String
sbvName = (sbvPrefix ++)

-- | The name SBV uses for an entity it defines itself, which should not be shown in models.
sbvHiddenName :: String -> String
sbvHiddenName = (sbvHiddenPrefix ++)
