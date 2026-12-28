-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Utils.SExpr
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Parsing of S-expressions (mainly used for parsing SMT-Lib get-value output)
-----------------------------------------------------------------------------

{-# LANGUAGE BangPatterns #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.Utils.SExpr ( SExpr(..), parseSExpr, parseSExprBinding, parseSymbolList, parseAssignments
                            , SMTTerm(..), parseSMTTerm, renderSMTTerm
                            , startSExpr, scanCommandLine, scanReplyLine, completeSExpr, inQuotedToken, flattenSExpr
                            , parseSExprFunction, makeHaskellFunction, formatFunctionResponse
                            , unQuote, simplifyECon, roundingModeName
                            , nameSupply
                            ) where

import Data.Bits   (setBit, testBit)
import Data.Char   (digitToInt, isDigit, isHexDigit, isSpace)
import Data.Either (partitionEithers)
import Data.List   (isPrefixOf, nubBy, intercalate)
import Data.Maybe  (fromMaybe)
import Data.Word   (Word32, Word64)

import qualified Data.List       as L
import qualified Data.Map.Strict as Map
import qualified Data.Text       as T

import Control.Monad (foldM)

import Numeric    (readInt, fromRat)

import Data.SBV.Core.AlgReals
import Data.SBV.Core.SizedFloats
import Data.SBV.Core.Data (nan, infinity, RoundingMode(..))

import Data.SBV.Utils.Lib (unBar, unQuote, nameSupply)

import Data.SBV.Utils.Numeric (fpIsEqualObjectH, wordToFloat, wordToDouble)

-- | ADT S-Expression format, suitable for representing get-model output of SMT-Lib
data SExpr = ECon           String
           | ENum           (Integer, Maybe Int, Bool)  -- Second argument is how wide the field was in bits, if known. Useful in FP parsing.
                                                        -- Third argument is true, if this was a boolean constant
           | EReal          AlgReal
           | EFloat         Float
           | EFloatingPoint FP
           | EDouble        Double
           | EApp           [SExpr]
           deriving Show

-- The command splitter, reply reader, comment filter and tokenizer must
-- agree on where punctuation has syntax. In particular, " is ordinary
-- inside |...|, and | and ; are ordinary inside a string. A doubled "
-- closes and immediately reopens string mode. Only the tokenizer needs
-- to decode the pair as a single character.
data Mode = Normal | QuotedSymbol | StringLiteral | Comment deriving Eq

nextMode :: Mode -> Char -> Mode
nextMode Normal        '|'  = QuotedSymbol
nextMode Normal        '"'  = StringLiteral
nextMode Normal        ';'  = Comment
nextMode QuotedSymbol  '|'  = Normal
nextMode StringLiteral '"'  = Normal
nextMode Comment       '\n' = Normal
nextMode mode          _    = mode

-- | Carry open parentheses and quoted tokens across physical lines.
data SExprState = SExprState !Int !Mode

startSExpr :: SExprState
startSExpr = SExprState 0 Normal

-- Scan commands and replies in their original representations. Both
-- T.lines and hGetLine remove the newline which terminates a comment.
scanCommandLine :: SExprState -> T.Text -> SExprState
scanCommandLine st line = step (T.foldl' step st line) '\n'

scanReplyLine :: SExprState -> String -> SExprState
scanReplyLine st line = step (L.foldl' step st line) '\n'

step :: SExprState -> Char -> SExprState
step (SExprState n Normal) '(' = SExprState (n + 1) Normal
step (SExprState n Normal) ')' = SExprState (n - 1) Normal
step (SExprState n mode)   c   = SExprState n (nextMode mode c)

inQuotedToken :: SExprState -> Bool
inQuotedToken (SExprState _ mode) = mode == QuotedSymbol || mode == StringLiteral

-- Return malformed input with excess closing parentheses to the parser
-- instead of waiting for a continuation that cannot correct it.
completeSExpr :: SExprState -> Bool
completeSExpr (SExprState n mode) = n <= 0 && mode == Normal

-- | cvc5 takes one command per line. Remove comments and flatten
-- whitespace only outside quoted tokens. Keep the newline after a comment
-- as a space so that adjacent tokens cannot run together.
flattenSExpr :: T.Text -> T.Text
flattenSExpr = T.concat . chunks
  where -- Keep the original text until a comment or whitespace needs editing.
        chunks input
          | T.null input = []
          | True         = go Normal 0 input
          where go mode !n t = case T.uncons t of
                  Nothing        -> [input]
                  Just (c, rest) -> case nextMode mode c of
                    Comment       -> T.take n input : chunks (T.dropWhile (/= '\n') rest)
                    Normal
                      | c /= ' ' && isSpace c -> T.take n input : T.singleton ' ' : chunks rest
                      | True                  -> go Normal (n+1) rest
                    QuotedSymbol  -> go QuotedSymbol  (n+1) rest
                    StringLiteral -> go StringLiteral (n+1) rest

-- | Tokenize a solver reply.
tokenize :: String -> [String]
tokenize = tokenizeWith (\tok _ _ -> tok)

-- The callback receives the decoded token and the original input suffixes at
-- its start and end. Retaining these boundaries lets display code take exact
-- source slices without changing the tokens used for parsing.
tokenizeWith :: (String -> String -> String -> a) -> String -> [a]
tokenizeWith retain inp = go inp []
 where go "" sofar = reverse sofar

       go (c:cs) sofar
          | isSpace c = go (dropWhile isSpace cs) sofar

       go src@('(':cs) sofar = go cs (retain "(" src cs : sofar)
       go src@(')':cs) sofar = go cs (retain ")" src cs : sofar)

       go src@(':':':':cs) sofar = go cs (retain "::" src cs : sofar)

       go src@(':':cs) sofar = case atom cs of
                                (pre, rest) -> go rest (retain (':':pre) src rest : sofar)

       go src@(c:cs) sofar = case nextMode Normal c of
         Comment       -> go (dropWhile (/= '\n') cs) sofar
         QuotedSymbol  -> quoted QuotedSymbol
         StringLiteral -> quoted StringLiteral
         Normal        -> let (tok, rest) = atom src in go rest (retain tok src rest : sofar)
         where quoted mode = let (tok, rest) = grab mode cs []
                             in go rest (retain tok src rest : sofar)

               -- Include the closing delimiter in the reversal, avoiding
               -- a second copy of the entire string or quoted symbol.
               finish acc rest = (c : reverse (c:acc), rest)

               grab _             []           acc = finish acc []
               grab StringLiteral ('"':'"':xs) acc = grab StringLiteral xs ('"':acc)
               grab mode          (x:xs)       acc
                 | nextMode mode x == Normal = finish acc xs
                 | True                      = grab mode xs (x:acc)

       -- Locate the end first so that we only copy the token itself.
       atom src = walk 0 src
         where walk !n (c:cs)
                 | not (isSpace c || c `elem` "():" || nextMode Normal c /= Normal) = walk (n+1) cs
               walk n rest = (take n src, rest)

-- | We normally use 'SExpr', which normalizes solver replies to extract values.
-- We use 'SMTTerm' only when blocking a non-table function model in @allSat@
-- or renaming inputs in abducts. Both need to preserve the SMT-LIB syntax,
-- including literal spellings, bit widths and singleton applications.
-- In these two cases we parse the original reply twice, once as 'SExpr'
-- and once as 'SMTTerm'. We never convert between the two representations.
data SMTTerm = Atom String | App [SMTTerm]

renderSMTTerm :: SMTTerm -> String
renderSMTTerm (Atom s) = s
renderSMTTerm (App ts) = "(" ++ unwords (map renderSMTTerm ts) ++ ")"

parseSMTTerm :: String -> Maybe SMTTerm
parseSMTTerm input = do (term, []) <- parse (tokenize input)
                        pure term
  where parse []        = Nothing
        parse (")":_)   = Nothing
        parse ("(":ts)  = args [] ts
        parse (t:ts)    = Just (Atom (restore t), ts)

        args acc (")":ts) = Just (App (reverse acc), ts)
        args acc ts       = do (t, rest) <- parse ts
                               args (t:acc) rest

        -- The tokenizer decoded doubled quotes inside string literals.
        restore ('"':s) = '"' : concatMap escape (init s) ++ "\""
        restore t       = t
        escape '"'      = "\"\""
        escape c        = [c]

-- | Unsat cores and assumption lists contain names, never values. Keep
-- the original tokens so that e.g. -01 and -1 remain distinct.
parseSymbolList :: String -> Maybe [String]
parseSymbolList input = case tokenize input of
  "(" : rest -> names rest
  _          -> Nothing
  where names [")"]                  = Just []
        names (n:ns) | isSymbol n    = (unBar n :) <$> names ns
        names _                      = Nothing

        isSymbol ('"':_) = False
        isSymbol n       = n /= "(" && n /= ")"

-- | Only the second item in each get-assignment pair is a value.
parseAssignments :: String -> Maybe [(String, Bool)]
parseAssignments input = case tokenize input of
  "(" : rest -> pairs rest
  _          -> Nothing
  where pairs [")"] = Just []
        pairs ("(" : n : v : ")" : rest)
          | n /= "(", n /= ")", Just b <- lookup v bools
          = ((unBar (unQuote n), b) :) <$> pairs rest
        pairs _ = Nothing

        bools = [("true", True), ("false", False), ("1", True), ("0", False)]

-- | Parse a string into an SExpr, potentially failing with an error message
parseSExpr :: String -> Either String SExpr
parseSExpr = parseReply Nothing

-- | Parse a single get-value binding. Compare its name before interpreting
-- any numeric tokens: a solver may print |-01| as -01, and bv123 is a
-- perfectly good name here even though it denotes a number in (_ bv123 8).
parseSExprBinding :: String -> String -> Either String SExpr
parseSExprBinding nm = parseReply (Just nm)

parseReply :: Maybe String -> String -> Either String SExpr
parseReply expected inp = case expected of
  Nothing -> do (sexp, extras) <- parse inpToks
                if null extras
                   then case sexp of
                          EApp [ECon "error", ECon er] -> Left $ "Solver returned an error: " ++ er
                          _                            -> pure sexp
                   else die "Extra tokens after valid input"
  Just nm
    | "(" : "(" : actual : toks <- inpToks, unBar actual == unBar nm
    -> do (values, rest) <- parseApp toks []
          case (values, rest) of
            ([v], [")"]) -> pure v
            _            -> die "Expected a single value binding"
    | True -> die $ "Expected a binding for " ++ nm
  where inpToks = tokenize inp

        die w = Left $  "SBV.Provers.SExpr: Failed to parse S-Expr: " ++ w
                     ++ "\n*** Input : <" ++ inp ++ ">"

        parse []         = die "ran out of tokens"
        parse ("(":toks) = do (f, r) <- parseApp toks []
                              f' <- cvt (EApp f)
                              pure (f', r)
        parse (")":_)    = die "extra tokens after close paren"
        parse [tok]      = do t <- pTok tok
                              pure (t, [])
        parse _          = die "ill-formed s-expr"

        parseApp []         _     = die "failed to grab s-expr application"
        parseApp (")":toks) sofar = pure (reverse sofar, toks)
        parseApp ("(":toks) sofar = do (f, r) <- parse ("(":toks)
                                       parseApp r (f : sofar)
        parseApp (tok:toks) sofar = do t <- pTok tok
                                       parseApp toks (t : sofar)

        pTok "false" = pure $ ENum (0, Nothing, True)
        pTok "true"  = pure $ ENum (1, Nothing, True)

        pTok ('0':'b':r)                                 = binary r
        pTok ('#':'b':r)                                 = binary r
        pTok ('#':'x':r)                                 = numeral 16 isHexDigit id (Just 4) r
        pTok ('b':'v':r) | not (null r) && all isDigit r = decimal id r
        pTok n@(c:_)         | isDigit c                 = if all intChar n then decimal id n     else getReal n
        pTok n@('-':r@(c:_)) | isDigit c                 = if all intChar r then decimal negate r else getReal n
        pTok n                                           = pure $ ECon n

        intChar c    = c == '-' || isDigit c
        binary       = numeral 2 (\c -> c == '0' || c == '1') id (Just 1)
        decimal sign = numeral 10 isDigit sign Nothing

        -- Accumulate directly when every value of this width fits in a Word64.
        -- Use readInt for larger values. Leading zeros count toward the width
        -- of a bit-vector, including floating-point components.
        numeral base valid sign bits digits
          | null digits                                       = bad
          | maybe (len <= 19) (<= 64) width                   = go 0 digits
          | [(n, "")] <- readInt base valid digitToInt digits = number n
          | True                                              = bad
          where len      = length digits
                width    = (* len) <$> bits
                number n = pure $ ENum (sign n, width, False)
                bad      = die "cannot read number"

                go :: Word64 -> String -> Either String SExpr
                go !n [] = number (toInteger n)
                go !n (c:cs)
                  | valid c = go (n * fromInteger base + fromIntegral (digitToInt c)) cs
                  | True    = bad

        getReal n = pure $ EReal $ mkPolyReal (Left (exact, n'))
          where exact = not ("?" `isPrefixOf` reverse n)
                n' | exact = n
                   | True  = init n

        fst3 (a, _, _) = a
        snd3 (_, b, _) = b
        thd3 (_, _, c) = c

        -- simplify numbers and root-obj values
        cvt (EApp [ECon "to_int",  EReal a])                       = pure $ EReal a   -- ignore the "casting"
        cvt (EApp [ECon "to_real", EReal a])                       = pure $ EReal a   -- ignore the "casting"
        cvt (EApp [ECon "/", EReal a, EReal b])                    = pure $ EReal (a / b)
        cvt (EApp [ECon "/", EReal a, ENum  b])                    = pure $ EReal (a                    / fromInteger (fst3 b))
        cvt (EApp [ECon "/", ENum  a, EReal b])                    = pure $ EReal (fromInteger (fst3 a) /             b      )
        cvt (EApp [ECon "/", ENum  a, ENum  b])                    = pure $ EReal (fromInteger (fst3 a) / fromInteger (fst3 b))
        cvt (EApp [ECon "-", EReal a])                             = pure $ EReal (-a)
        cvt (EApp [ECon "-", ENum a])                              = pure $ ENum  (-(fst3 a), snd3 a, thd3 a)

        -- Indexed bit-vector literal, e.g. (_ bv0 16)
        cvt (EApp [ECon "_", ENum a, ENum _b])                     = pure $ ENum a
        cvt (EApp [ECon "root-obj", EApp (ECon "+":trms), ENum k]) = do ts <- mapM getCoeff trms
                                                                        pure $ EReal $ mkPolyReal (Right (fst3 k, ts))
        cvt (EApp [ECon "as", n, EApp [ECon "_", ECon "FloatingPoint", ENum (11, _, _), ENum (53, _, _)]]) = getDouble n
        cvt (EApp [ECon "as", n, EApp [ECon "_", ECon "FloatingPoint", ENum ( 8, _, _), ENum (24, _, _)]]) = getFloat  n
        cvt (EApp [ECon "as", n, ECon "Float64"])                                                          = getDouble n
        cvt (EApp [ECon "as", n, ECon "Float32"])                                                          = getFloat  n

        -- Deal with CVC5's algebraic reals. This is very crude!
        cvt x@(EApp (ECon "_" : ECon "real_algebraic_number" : rest)) =
            let isComma (ECon ",") = True
                isComma _          = False

                get (ENum    (n, _, _))            = pure $ fromIntegral n
                get (EReal   (AlgRational True r)) = pure r
                get (EFloat  f)                    = pure $ toRational f
                get (EDouble d)                    = pure $ toRational d
                get t                              = die $ "Cannot get a CVC5 real-algebraic bound from: " ++ show t

            in case drop 1 (dropWhile (not . isComma) rest) of
                [EApp [n1, n2], _] -> do low  <- get n1
                                         high <- get n2
                                         pure $ EReal $ AlgInterval (OpenPoint low) (OpenPoint high)
                _                  -> die $ "Cannot parse a CVC5 real-algebraic number from: " ++ show x

        -- NB. Note the lengths on the mantissa for the following two are 23/52; not 24/53!
        cvt (EApp [ECon "fp",    ENum (s, Just 1, _), ENum ( e, Just  8, _), ENum (m, Just 23, _)]) = pure $ EFloat         $ getTripleFloat  s e m
        cvt (EApp [ECon "fp",    ENum (s, Just 1, _), ENum ( e, Just 11, _), ENum (m, Just 52, _)]) = pure $ EDouble        $ getTripleDouble s e m
        cvt (EApp [ECon "fp",    ENum (s, Just 1, _), ENum ( e, Just eb, _), ENum (m, Just sb, _)]) = pure $ EFloatingPoint $ fpFromRawRep (s == 1) (e, eb) (m, sb+1)

        cvt (EApp [ECon "_",     ECon "NaN",       ENum ( 8, _, _),       ENum (24, _, _)])         = pure $ EFloat           nan
        cvt (EApp [ECon "_",     ECon "NaN",       ENum (11, _, _),       ENum (53, _, _)])         = pure $ EDouble          nan
        cvt (EApp [ECon "_",     ECon "NaN",       ENum (eb, _, _),       ENum (sb, _, _)])         = pure $ EFloatingPoint $ fpNaN (fromIntegral eb) (fromIntegral sb)

        cvt (EApp [ECon "_",     ECon "+oo",       ENum ( 8, _, _),       ENum (24, _, _)])         = pure $ EFloat           infinity
        cvt (EApp [ECon "_",     ECon "+oo",       ENum (11, _, _),       ENum (53, _, _)])         = pure $ EDouble          infinity
        cvt (EApp [ECon "_",     ECon "+oo",       ENum (eb, _, _),       ENum (sb, _, _)])         = pure $ EFloatingPoint $ fpInf False (fromIntegral eb) (fromIntegral sb)

        cvt (EApp [ECon "_",     ECon "-oo",       ENum ( 8, _, _),       ENum (24, _, _)])         = pure $ EFloat         $ -infinity
        cvt (EApp [ECon "_",     ECon "-oo",       ENum (11, _, _),       ENum (53, _, _)])         = pure $ EDouble        $ -infinity
        cvt (EApp [ECon "_",     ECon "-oo",       ENum (eb, _, _),       ENum (sb, _, _)])         = pure $ EFloatingPoint $ fpInf True (fromIntegral eb) (fromIntegral sb)

        cvt (EApp [ECon "_",     ECon "+zero",     ENum ( 8, _, _),       ENum (24, _, _)])         = pure $ EFloat  0
        cvt (EApp [ECon "_",     ECon "+zero",     ENum (11, _, _),       ENum (53, _, _)])         = pure $ EDouble 0
        cvt (EApp [ECon "_",     ECon "+zero",     ENum (eb, _, _),       ENum (sb, _, _)])         = pure $ EFloatingPoint $ fpZero False (fromIntegral eb) (fromIntegral sb)

        cvt (EApp [ECon "_",     ECon "-zero",     ENum ( 8, _, _),       ENum (24, _, _)])         = pure $ EFloat         $ -0
        cvt (EApp [ECon "_",     ECon "-zero",     ENum (11, _, _),       ENum (53, _, _)])         = pure $ EDouble        $ -0
        cvt (EApp [ECon "_",     ECon "-zero",     ENum (eb, _, _),       ENum (sb, _, _)])         = pure $ EFloatingPoint $ fpZero True (fromIntegral eb) (fromIntegral sb)

        cvt x                                                                                       = pure x

        getCoeff (EApp [ECon "*", ENum k, EApp [ECon "^", ECon "x", ENum p]]) = pure (fst3 k, fst3 p)  -- kx^p
        getCoeff (EApp [ECon "*", ENum k,                 ECon "x"        ] ) = pure (fst3 k,      1)  -- kx
        getCoeff (                        EApp [ECon "^", ECon "x", ENum p] ) = pure (     1, fst3 p)  --  x^p
        getCoeff (                                        ECon "x"          ) = pure (     1,      1)  --  x
        getCoeff (                ENum k                                    ) = pure (fst3 k,      0)  -- k
        getCoeff x = die $ "Cannot parse a root-obj,\nProcessing term: " ++ show x
        getDouble (ECon s)  = case (s, rdFP (dropWhile (== '+') s)) of
                                ("plusInfinity",  _     ) -> pure $ EDouble infinity
                                ("minusInfinity", _     ) -> pure $ EDouble (-infinity)
                                ("oo",            _     ) -> pure $ EDouble infinity
                                ("-oo",           _     ) -> pure $ EDouble (-infinity)
                                ("zero",          _     ) -> pure $ EDouble 0
                                ("-zero",         _     ) -> pure $ EDouble (-0)
                                ("NaN",           _     ) -> pure $ EDouble nan
                                (_,               Just v) -> pure $ EDouble v
                                _               -> die $ "Cannot parse a double value from: " ++ s
        getDouble (EApp [_, s, _, _]) = getDouble s
        getDouble (EReal r) = pure $ EDouble $ fromRat $ toRational r
        getDouble x         = die $ "Cannot parse a double value from: " ++ show x
        getFloat (ECon s)   = case (s, rdFP (dropWhile (== '+') s)) of
                                ("plusInfinity",  _     ) -> pure $ EFloat infinity
                                ("minusInfinity", _     ) -> pure $ EFloat (-infinity)
                                ("oo",            _     ) -> pure $ EFloat infinity
                                ("-oo",           _     ) -> pure $ EFloat (-infinity)
                                ("zero",          _     ) -> pure $ EFloat 0
                                ("-zero",         _     ) -> pure $ EFloat (-0)
                                ("NaN",           _     ) -> pure $ EFloat nan
                                (_,               Just v) -> pure $ EFloat v
                                _               -> die $ "Cannot parse a float value from: " ++ s
        getFloat (EReal r)  = pure $ EFloat $ fromRat $ toRational r
        getFloat (EApp [_, s, _, _]) = getFloat s
        getFloat x          = die $ "Cannot parse a float value from: " ++ show x

-- | Parses the Z3 floating point formatted numbers like so: 1.321p5/1.2123e9 etc.
rdFP :: (Read a, RealFloat a) => String -> Maybe a
rdFP s = case break (`elem` "pe") s of
           (m, 'p':e) -> rd m >>= \m' -> rd e >>= \e' -> pure $ m' * ( 2 ** e')
           (m, 'e':e) -> rd m >>= \m' -> rd e >>= \e' -> pure $ m' * (10 ** e')
           (m, "")    -> rd m
           _          -> Nothing
 where rd v = case reads v of
                [(n, "")] -> Just n
                _         -> Nothing

-- | Convert an (s, e, m) triple to a float value
getTripleFloat :: Integer -> Integer -> Integer -> Float
getTripleFloat s e m = wordToFloat w32
  where sign      = [s == 1]
        expt      = [e `testBit` i | i <- [ 7,  6 .. 0]]
        mantissa  = [m `testBit` i | i <- [22, 21 .. 0]]
        positions = [i | (i, b) <- zip [31, 30 .. 0] (sign ++ expt ++ mantissa), b]
        w32       = foldr (flip setBit) (0::Word32) positions

-- | Convert an (s, e, m) triple to a float value
getTripleDouble :: Integer -> Integer -> Integer -> Double
getTripleDouble s e m = wordToDouble w64
  where sign      = [s == 1]
        expt      = [e `testBit` i | i <- [10,  9 .. 0]]
        mantissa  = [m `testBit` i | i <- [51, 50 .. 0]]
        positions = [i | (i, b) <- zip [63, 62 .. 0] (sign ++ expt ++ mantissa), b]
        w64       = foldr (flip setBit) (0::Word64) positions

-- | Parse a function like value. These come in two flavors: Either in the form of
-- a store-expression or a lambda-expression. So we handle both here.
parseSExprFunction :: SExpr -> Maybe (Either String ([([SExpr], SExpr)], SExpr))
parseSExprFunction e
  | Just r <- parseLambdaExpression  e = Just (Right r)
  | Just r <- parseSetLambda         e = Just (Right r)
  | Just r <- parseStoreAssociations e = Just r
  | True                               = Nothing         -- out-of luck. NB. This is where we would add support for other solvers!

-- | Parse a set-lambda expression, which is literally a lambda function, that might look like this:
--        (lambda ((x!1 String))
--          (or (not (or (= x!1 "o") (= x!1 "l") (= x!1 "e") (= x!1 "h")))
--              (= x!1 "o")
--              (= x!1 "l")
--              (= x!1 "e")
--              (= x!1 "h")))
--   For this, we do a little bit of an interpretative dance to see if we can "construct" the necessary expression.
--
--   In parsed form:
--      EApp [ECon "lambda",EApp [EApp [ECon "x!1",ECon "String"]],EApp [ECon "not",EApp [ECon "or",EApp [ECon "=",ECon "x!1",ECon "\"e\""],EApp [ECon "=",ECon "x!1",ECon "\"l\""]]]]
--
--   This is by no means comprehensive, and is quite crude, but hopefully covers the cases we see in practice.
parseSetLambda :: SExpr -> Maybe ([([SExpr], SExpr)], SExpr)
parseSetLambda funExpr = case funExpr of
                               EApp [l@(ECon "lambda"), bv@(EApp [EApp [ECon _, _]]), body] -> go (\bd -> EApp [l, bv, bd]) body
                               _                                                            -> Nothing
  where go mkLambda = build
         where build (EApp [ECon "not",  rest      ]) =         neg =<<      build rest
               build (EApp (ECon "or"  : rest@(_:_))) = foldM1 disj =<< mapM build rest
               build (EApp (ECon "and" : rest@(_:_))) = foldM1 conj =<< mapM build rest
               build other                            = parseLambdaExpression (mkLambda other)

        -- We're guaranteed by above construction that foldM1 will never take an empty list (due to rest@(_:_) pattern match.)
        foldM1 _ []     = error "Data.SBV.parseSetLambda: Impossible happened; empty arg to foldM1"
        foldM1 f (x:xs) = foldM f x xs

        checkBool (ENum (1, Nothing, True)) = True
        checkBool (ENum (0, Nothing, True)) = True
        checkBool _                         = False

        negBool (ENum (1, Nothing, _)) = ENum (0, Nothing, True)
        negBool _                      = ENum (1, Nothing, True)

        orBool t@(ENum (1, Nothing, _)) _                        = t
        orBool _                        t@(ENum (1, Nothing, _)) = t
        orBool _ _                                               = ENum (0, Nothing, True)

        andBool f@(ENum (0, Nothing, _)) _                        = f
        andBool _                        f@(ENum (0, Nothing, _)) = f
        andBool _ _                                               = ENum (1, Nothing, True)

        neg :: ([([SExpr], SExpr)], SExpr) -> Maybe ([([SExpr], SExpr)], SExpr)
        neg (rows, dflt)
         | all checkBool (dflt : map snd rows) = Just ([(e, negBool r) | (e, r) <- rows], negBool dflt)
         | True                                = Nothing

        disj, conj :: ([([SExpr], SExpr)], SExpr) -> ([([SExpr], SExpr)], SExpr) -> Maybe ([([SExpr], SExpr)], SExpr)
        disj = bin orBool
        conj = bin andBool

        bin f rd1@(rows1, dflt1) rd2@(rows2, dflt2)
          | all checkBool (dflt1 : dflt2 : map snd rows1 ++ map snd rows2) = Just (combine f rd1 rd2)
          | True                                                           = Nothing

        -- Since we don't have equality over SExprs (can of worms!), we use "show" equality here. The ice is thin, but it works!
        combine f (rows1, dflt1) (rows2, dflt2) = (rows, f dflt1 dflt2)
          where rows = map calc $ nubBy (\x y -> show x == show y) (map fst rows1 ++ map fst rows2)

                calc :: [SExpr] -> ([SExpr], SExpr)
                calc args = (args, f (find rows1 dflt1 args) (find rows2 dflt2 args))

                find rs d a = case [r | (v, r) <- rs, show v == show a] of
                               []  -> d
                               [x] -> x
                               x   -> error $ unlines [ "Data.SBV.parseSetLambda: Impossible happened while combining rows."
                                                      , "   First row  :"   ++ show rows1
                                                      , "   First dflt :"  ++ show dflt1
                                                      , "   Second row :"  ++ show rows2
                                                      , "   Second dflt:" ++ show dflt2
                                                      , "   Looking for: " ++ show a
                                                      , "Multiple matches found: " ++ show x
                                                      ]

-- | Parse a lambda expression, most likely z3 specific. There's some guess work
-- involved here regarding how z3 produces lambda-expressions; while we try to
-- be flexible, this is certainly not a full fledged parser. But hopefully it'll
-- cover everything z3 will throw at it.
parseLambdaExpression :: SExpr -> Maybe ([([SExpr], SExpr)], SExpr)
parseLambdaExpression funExpr = case squashLambdas funExpr of
                                  EApp [ECon "lambda", EApp params, body] -> mapM getParam params >>= flip lambda body >>= chainAssigns
                                  _                                       -> Nothing
  where -- convert (lambda p1 (lambda p2 body)) to (lambda (p1 ++ p2) body)
        squashLambdas (EApp  [ECon "lambda", EApp p1
                                           , EApp [ECon "lambda", EApp p2, body]])
                            = squashLambdas $ EApp [ECon "lambda", EApp (p1 ++ p2), body]
        squashLambdas other = other

        getParam (EApp [ECon v, ECon ty]) = Just (v, ty == "Bool")
        getParam (EApp [ECon v, _      ]) = Just (v, False)
        getParam _                        = Nothing

        lambda :: [(String, Bool)]  -- Bool is True if this is a boolean variable. Otherwise we don't keep track of the type
               -> SExpr -> Maybe [Either ([SExpr], SExpr) SExpr]
        lambda params body = reverse <$> go [] body
          where true  = ENum (1, Nothing, True)
                false = ENum (0, Nothing, True)

                go :: [Either ([SExpr], SExpr) SExpr] -> SExpr -> Maybe [Either ([SExpr], SExpr) SExpr]
                go sofar (EApp [ECon "ite", selector, thenBranch, elseBranch])
                  = do s  <- select selector
                       tB <- go [] thenBranch
                       case cond s tB of
                          Just sv -> go (Left sv : sofar) elseBranch
                          _       -> Nothing

                -- Catch cases like: x = a)
                go sofar inner@(EApp [ECon "=", _, _])
                  = go sofar (EApp [ECon "ite", inner, true, false])

                -- Catch cases like: not x
                go sofar (EApp [ECon "not", inner])
                  = go sofar (EApp [ECon "ite", inner, false, true])

                -- Catch (or x y z..)
                go sofar (EApp (ECon "or" : elts))
                  = let xform []     = false
                        xform [x]    = x
                        xform (x:xs) = EApp [ECon "ite", x, true, xform xs]
                    in go sofar $ xform elts

                -- Catch (and x y z..)
                go sofar (EApp (ECon "and" : elts))
                  = let xform []     = true
                        xform [x]    = x
                        xform (x:xs) = EApp [ECon "ite", x, xform xs, false]
                    in go sofar $ xform elts

                -- z3 sometimes puts together a bunch of booleans as final expression,
                -- see if we can catch that.
                go sofar e
                 | Just s <- select e
                 = go (Left (s, true) : sofar) false

                -- Otherwise, just treat it as an "unknown" arbitrary expression
                -- as the default. It could be something arbitrary of course, but it's
                -- too complicated to parse; and hopefully this is good enough.
                go sofar e = Just $ Right e : sofar

                cond :: [SExpr] -> [Either ([SExpr], SExpr) SExpr] -> Maybe ([SExpr], SExpr)
                cond s [Right v] = Just (s, v)
                cond _ _         = Nothing

                -- select takes the condition of an ite, and returns precisely what match is done to the parameters
                select :: SExpr -> Maybe [SExpr]
                select e
                   | Just dict <- build e [] = mapM (`lookup` dict) paramNames
                   | True                    = Nothing
                  where paramNames = map fst params

                        -- build a dictionary of assignments from the scrutinee
                        build :: SExpr -> [(String, SExpr)] -> Maybe [(String, SExpr)]
                        build (EApp (ECon "and" : rest)) sofar = let next _ Nothing  = Nothing
                                                                     next c (Just x) = build c x
                                                                 in foldr next (Just sofar) rest

                        build expr sofar | Just (v, r) <- grok expr, v `elem` paramNames = Just $ (v, r) : sofar
                                         | True                                          = Nothing

                        -- See if we can figure out what z3 is telling us; hopefully this
                        -- mapping covers everything we can see:
                        grok (EApp [ECon "=", ECon v, r]) = Just (v, r)
                        grok (EApp [ECon "=", r, ECon v]) = Just (v, r)
                        grok (EApp [ECon "not", ECon v])  = Just (v, false) -- boolean negation, require it to be false
                        grok (ECon v)                     = case v `lookup` params of
                                                               Just True -> Just (v, true)  -- boolean identity, require it to be true
                                                               _         -> Nothing

                        -- Tough luck, we couldn't understand:
                        grok _ = Nothing

-- | Parse a series of associations in the array notation, things that look like:
--
--     (store (store ((as const Array) 12) 3 5 9) 5 6 75)
--
-- This is (most likely) entirely Z3 specific. So, we might have to tweak it for other
-- solvers; though it isn't entirely clear how to do that as we do not know what solver
-- we're using here. The trick is to handle all of possible SExpr's we see.
-- We'll cross that bridge when we get to it.
--
-- NB. In case there's no "constraint" on the UI, Z3 produces the self-referential model:
--
--    (x (_ as-array x))
--
-- So, we specifically handle that here, by returning a Left of that name.
parseStoreAssociations :: SExpr -> Maybe (Either String ([([SExpr], SExpr)], SExpr))
parseStoreAssociations (EApp [ECon "_", ECon "as-array", ECon nm]) = Just $ Left nm
parseStoreAssociations e                                           = Right <$> (chainAssigns =<< vals e)
    where vals :: SExpr -> Maybe [Either ([SExpr], SExpr) SExpr]
          vals (EApp [EApp [ECon "as", ECon "const", ECon "Array"],            defVal]) = pure [Right defVal]
          vals (EApp [EApp [ECon "as", ECon "const", EApp (ECon "Array" : _)], defVal]) = pure [Right defVal]
          vals (EApp (ECon "store" : prev : argsVal)) | length argsVal >= 2             = do rest <- vals prev
                                                                                             pure $ Left (init argsVal, last argsVal) : rest
          vals term@(EApp (ECon "let" : _))                                             = resolveTableLets term >>= vals
          vals _                                                                        = Nothing

-- Z3 splits large store chains across nested lets. SMT-LIB bindings in
-- one group are simultaneous, so every right-hand side sees the outer
-- environment. Return the shared value directly at each use.
resolveTableLets :: SExpr -> Maybe SExpr
resolveTableLets = go Map.empty
  where go env (EApp [ECon "let", EApp bindings, body]) = do
          pairs <- mapM (binding env) bindings
          let locals = Map.fromList pairs
          if null pairs || Map.size locals /= length pairs
             then Nothing
             else go (Map.union locals env) body
        -- A quoted symbol such as |"x"| must not replace the string "x".
        go _   e@(ECon ('"':_)) = Just e
        go env e@(ECon name)    = Just $ Map.findWithDefault e (unBar name) env
        -- Only substitute in term arguments. Leave sorts and indexed
        -- identifiers alone and decline terms with other binders.
        go _ (EApp (ECon op : _)) | op `elem` ["let", "lambda", "forall", "exists", "match"] = Nothing
        go _ e@(EApp (ECon op : _)) | op `elem` ["as", "_"] = Just e
        go env (EApp (op : args)) = EApp . (op :) <$> mapM (go env) args
        go _ e = Just e

        binding env (EApp [ECon name, rhs]) = (,) (unBar name) <$> go env rhs
        binding _ _ = Nothing

-- | Turn a sequence of left-right chain assignments (condition + free) into a single chain
-- NB. We make sure the results here are unique, i.e., there's only one assignment to each unique entry
chainAssigns :: [Either ([SExpr], SExpr) SExpr] -> Maybe ([([SExpr], SExpr)], SExpr)
chainAssigns chain = regroup $ partitionEithers chain
  where regroup (vs, [d]) = Just (checkDup vs, d)
        regroup _         = Nothing

        -- If we get into a case like this:
        --
        --     (store (store a 1 2) 1 3)
        --
        -- then we need to drop the 1->2 assignment!
        --
        -- The way we parse these, the first assignment wins.
        -- NB. I'm not sure if solvers actually would return duplicate assignments, but just being safe here. (i.e.,
        -- this duplication may actually never happen in practice.)
        checkDup :: [([SExpr], SExpr)] -> [([SExpr], SExpr)]
        checkDup []              = []
        checkDup (a@(key, _):as) = a : checkDup [r | r@(key', _) <- as, not (key `sameKey` key')]

        sameKey :: [SExpr] -> [SExpr] -> Bool
        sameKey as bs
          | length as == length bs = and $ zipWith same as bs
          | True                   = error $ "Data.SBV: Differing length of key received in chainAssigns: " ++ show (as, bs)

        -- We don't want to derive Eq; as this is more careful on floats and such
        same :: SExpr -> SExpr -> Bool
        same x y = case (x, y) of
                     (ECon a,            ECon b)            -> a == b
                     (ENum (i, _, _),    ENum (j, _, _))    -> i == j
                     (EReal a,           EReal b)           -> algRealStructuralEqual a b
                     (EFloat  f1,        EFloat  f2)        -> fpIsEqualObjectH f1 f2
                     (EDouble d1,        EDouble d2)        -> fpIsEqualObjectH d1 d2
                     (EFloatingPoint a1, EFloatingPoint a2) -> fpIsEqualObjectH a1 a2
                     (EApp as,           EApp bs)           -> length as == length bs && and (zipWith same as bs)
                     (e1,                e2)                -> if eRank e1 == eRank e2
                                                               then error $ "Data.SBV: You've found a bug in SBV! Please report: SExpr(same): " ++ show (e1, e2)
                                                          else False
        -- Defensive programming: It's too long to list all pair up, so we use this function and
        -- GHC's pattern-match completion warning to catch cases we might've forgotten. If
        -- you ever get the error line above fire, because you must've disabled the pattern-match
        -- completion check warning! Shame on you.
        eRank :: SExpr -> Int
        eRank ECon{}           = 0
        eRank ENum{}           = 1
        eRank EReal{}          = 2
        eRank EFloat{}         = 3
        eRank EFloatingPoint{} = 4
        eRank EDouble{}        = 5
        eRank EApp{}           = 6

-- Turn a parsed function value
--  "(lambda ((x!1 Int)) (+ 3 (* 2 x!1)))"
---  into
--  "F x = 3 + 2 * x"
-- if we can. We try but don't push too hard! This is only used for display purposes.
--
-- This isn't very fool-proof; can be confused if there are binding constructs etc.
-- Also, the generated text isn't necessarily fully Haskell acceptable.
-- But it seems to do an OK job for most common use cases.
makeHaskellFunction :: SExpr -> String -> Bool -> Maybe [String] -> Maybe String
makeHaskellFunction value nm isCurried mbArgs = do
  (args, bd) <- lambda value
  let params | isCurried = unwords args
             | True      = '(' : intercalate ", " args ++ ")"
  pure $ unBar nm ++ " " ++ params ++ " = " ++ bd

  where -- infinite supply of names; starting with the ones we're given
        preSupply = fromMaybe [] mbArgs

        lambda :: SExpr -> Maybe ([String], String)
        lambda (EApp [ECon "lambda", EApp args, bd]) = do as <- mapM getArg args
                                                          let env = zip as (nameSupply preSupply)
                                                          pure (map snd env, hprint env bd)
        lambda _                                     = Nothing

        getArg (EApp [ECon argName, _]) = Just argName
        getArg _                        = Nothing

-- | Format an already parsed function value. The caller validates the response
-- name. If lambda formatting fails, slice the original SMT-Lib value at token
-- boundaries. This preserves its exact spelling, whitespace, and comments;
-- rebuilding it from the normalized SExpr or decoded tokens would lose details.
formatFunctionResponse :: SExpr -> String -> String -> Bool -> Maybe [String] -> String
formatFunctionResponse value response nm isCurried mbArgs
  | Just formatted <- makeHaskellFunction value nm isCurried mbArgs
  = formatted
  | ("(", _, _) : ("(", _, _) : (actual, _, _) : rest <- tokenizeWith (,,) response
  , unBar actual == unBar nm
  , (")", _, _) : (")", _, _) : body@((_, _, end) : _) <- reverse rest
  , (_, start, _) : _ <- reverse body
  = raw $ take (length start - length end) start
  | True
  = raw response
  where raw s = nm ++ " = fromSMTLib " ++ s

-- | Only expand abbreviations when decoding a known RoundingMode.
-- In a function body without type information, RNE could be a user
-- constructor. The lowercase long names have no such ambiguity.
roundingModeName :: String -> String
roundingModeName "RNE" = show RoundNearestTiesToEven
roundingModeName "RNA" = show RoundNearestTiesToAway
roundingModeName "RTP" = show RoundTowardPositive
roundingModeName "RTN" = show RoundTowardNegative
roundingModeName "RTZ" = show RoundTowardZero
roundingModeName n     = longRoundingModeName n

longRoundingModeName :: String -> String
longRoundingModeName "roundNearestTiesToEven" = show RoundNearestTiesToEven
longRoundingModeName "roundNearestTiesToAway" = show RoundNearestTiesToAway
longRoundingModeName "roundTowardPositive"    = show RoundTowardPositive
longRoundingModeName "roundTowardNegative"    = show RoundTowardNegative
longRoundingModeName "roundTowardZero"        = show RoundTowardZero
longRoundingModeName n                        = n

-- | z3 prints uninterpreted values like this: T!val!4 or T_val_4. Turn that into T_4
simplifyECon :: String -> String
simplifyECon "" = ""
simplifyECon ('!':'v':'a':'l':'!':rest) = '_' : simplifyECon rest
simplifyECon ('_':'v':'a':'l':'_':rest) = '_' : simplifyECon rest
simplifyECon (c:cs) = c : simplifyECon cs

-- Print as a Haskell expression, with minimal parens.
-- This isn't fool-proof; but it does an OK job
hprint :: [(String, String)] -> SExpr -> String
hprint env = go (0 :: Int)
  where go p e = case e of
                   ECon n | Just a <- n `lookup` env -> a
                          | True                     -> simplifyECon (longRoundingModeName n)
                   ENum (1, _, True) -> "True"
                   ENum (0, _, True) -> "False"
                   ENum (i, _, _)    -> cnst i
                   EReal  a          -> cnst a
                   EFloat f          -> cnst f
                   EFloatingPoint f  -> cnst f
                   EDouble f         -> cnst f

                   -- Handle lets
                   EApp [ECon "let", EApp binders, rhs] ->
                       let getBind (EApp [ECon nm, def]) = simplifyECon nm ++ " = " ++  go 0 def
                           getBind bnd                   = go 0 bnd

                           binds = '{' : intercalate "; " (map getBind binders) ++ "}"
                       in parenIf (p >= 1) $ "let " ++ binds ++ " in " ++ go 0 rhs

                   -- few simps
                   EApp [ECon "not", EApp [ECon ">=", a, b]] -> go p $ EApp [ECon "<",  a, b]
                   EApp [ECon "not", EApp [ECon "<=", a, b]] -> go p $ EApp [ECon ">",  a, b]
                   EApp [ECon "not", EApp [ECon "<",  a, b]] -> go p $ EApp [ECon ">=", a, b]
                   EApp [ECon "not", EApp [ECon ">",  a, b]] -> go p $ EApp [ECon "<=", a, b]

                   -- Handle x + -y that z3 is fond of producing
                   EApp [ECon a, x, EApp [ECon m, ENum (-1, _, _), y]] | isPlus a && isTimes m -> go p $ EApp [ECon "-", x, y]

                   -- Handle x + -NUM that z3 is also fond of producing
                   EApp [ECon a, x, ENum (i, mw, bool)] | isPlus a && i < 0 -> go p $ EApp [ECon "-", x, ENum (-i, mw, bool)]

                   -- Handle -1 * x
                   EApp [ECon o, ENum (-1, _, _), b] | isTimes o -> parenIf (p >= 8) (neg (go 8 b))

                   -- Move additive constants to the right, multiplicative constants to the left
                   EApp [ECon o, x, y] | isPlus  o && isConst x && not (isConst y) -> go p $ EApp [ECon o, y, x]
                   EApp [ECon o, x, y] | isTimes o && isConst y && not (isConst x) -> go p $ EApp [ECon o, y, x]

                   -- Simp arithmetic
                   EApp (ECon o : xs) | isPlus  o -> recurse 6 (Just "+")  xs
                   EApp (ECon o : xs) | isMinus o -> recurse 6 (Just "-")  xs
                   EApp (ECon o : xs) | isTimes o -> recurse 7 (Just "*")  xs
                   EApp (ECon o : xs) | isDiv   o -> recurse 7 (Just "/")  xs

                   -- Booleans
                   EApp (ECon o : xs) | isLT    o -> recurse 4 (Just "<")  xs
                   EApp (ECon o : xs) | isLTE   o -> recurse 4 (Just "<=") xs
                   EApp (ECon o : xs) | isGT    o -> recurse 4 (Just ">")  xs
                   EApp (ECon o : xs) | isGTE   o -> recurse 4 (Just ">=") xs
                   EApp (ECon o : xs) | isAND   o -> recurse 3 (Just "&&") xs
                   EApp (ECon o : xs) | isOR    o -> recurse 2 (Just "||") xs
                   EApp (ECon o : xs) | isEQ    o -> recurse 4 (Just "==") xs

                   -- Otherwise, just do prefix
                   EApp xs                        -> recurse 9 Nothing xs

           where recurse p' (Just op) xs = parenIf (p >= p') $ intercalate (' ' : op ++ " ") (map (parenNeg . go p') xs)
                 recurse p' Nothing   xs = parenIf (p >= p') $ unwords                       (map (parenNeg . go p') xs)

        isConst ECon          {} = False
        isConst ENum          {} = True
        isConst EReal         {} = True
        isConst EFloat        {} = True
        isConst EFloatingPoint{} = True
        isConst EDouble       {} = True
        isConst EApp          {} = False

        parenNeg x@('-':_) = paren x
        parenNeg x         = x

        neg ('-':x) = x
        neg x       = '-' : parenIf (any isSpace x) x

        cnst x = case show x of
                  sx@('-' : _) -> paren sx
                  sx           -> sx

        paren r@('(':_) = r
        paren r         = '(' : r ++ ")"

        parenIf False r = r
        parenIf True  r = paren r

        isPlus  = (`elem` ["+",  "bvadd"])
        isTimes = (`elem` ["*",  "bvmul"])
        isMinus = (`elem` ["-",  "bvsub"])
        isDiv   = (`elem` ["/",  "bvdiv"])
        isLT    = (`elem` ["<",  "bvult", "bvslt", "fp.lt" ])
        isLTE   = (`elem` ["<=", "bvule", "bvsle", "fp.leq"])
        isGT    = (`elem` [">",  "bvugt", "bvsgt", "fp.gt" ])
        isGTE   = (`elem` [">=", "bvuge", "bvsge", "fp.gte"])
        isEQ    = (`elem` ["=",  "fp.eq"])
        isAND   = (== "and")
        isOR    = (== "or")

{- HLint ignore chainAssigns "Redundant if" -}
