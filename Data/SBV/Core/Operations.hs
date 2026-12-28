-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Core.Operations
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Constructors and basic operations on symbolic values
-----------------------------------------------------------------------------

{-# LANGUAGE BangPatterns        #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskellQuotes #-}
{-# LANGUAGE TupleSections       #-}
{-# LANGUAGE ViewPatterns        #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.Core.Operations
  (
  -- ** Basic constructors
    svTrue, svFalse, svBool
  , svInteger, svFloat, svDouble, svFloatingPoint, svRoundingMode
  , svReal, svEnumFromThenTo, svString, svChar
  -- ** Basic destructors
  , svAsBool, svAsInteger
  , svAsFloat, svAsDouble, svAsFP, svAsRoundingMode, cvAsRoundingMode
  , svNumerator, svDenominator
  -- ** Basic operations
  , svPlus, svTimes, svMinus, svUNeg, svAbs, svSignum
  , svDivide, svQuot, svRem, svQuotRem, svDivides
  , svEqual, svNotEqual, svStrongEqual, svImplies
  , svLessThan, svGreaterThan, svLessEq, svGreaterEq, svStructuralLessThan, svLexLess
  , svAnd, svOr, svXOr, svNot
  , svShl, svShr, svRol, svRor
  , svExtract, svJoin, svZeroExtend, svSignExtend
  , svIte, svLazyIte, svSymbolicMerge
  , svSelect, selectPrefix
  , svSign, svUnsign, svSetBit, svWordFromBE, svWordFromLE
  , svExp, svFromIntegral
  , svFPNaN, svFPInf, svFPZero
  , svFPFromIntegerLit, svFPFromRationalLit
  , svFPIsZero, svFPIsInfinite, svFPIsNegative, svFPIsPositive
  , svFPIsNaN, svFPIsNormal, svFPIsSubnormal
  , svFPAdd, svFPSub, svFPMul, svFPDiv, svFPRem, svFPMin, svFPMax
  , svFPFMA, svFPAbs, svFPNeg, svFPRoundToIntegral, svFPSqrt
  , svCastToFP, svCastFromFP
  -- ** Overflows
  , svMkOverflow1, svMkOverflow2
  -- ** Derived operations
  , svToWord1, svFromWord1, svTestBit
  , svShiftLeft, svShiftRight
  , svRotateLeft, svRotateRight
  , svBarrelRotateLeft, svBarrelRotateRight
  , svBlastLE, svBlastBE
  , svAddConstant, svIncrement, svDecrement
  , svSWord32AsFloat, svSWord64AsDouble, svSWordAsFloatingPoint
  , svFloatAsSWord32, svDoubleAsSWord64, svFloatingPointAsSWord
  -- Utils
  , mkSymOp
  )
  where

import Prelude hiding (Foldable(..))
import Data.Bits (Bits(..))
import Data.List (genericIndex, genericLength, genericTake, foldr, length, foldl', elem, nub, sort, null, elemIndex)

import Data.Maybe (isNothing, fromMaybe)

import Data.SBV.Core.AlgReals
import Data.SBV.Core.Kind
import Data.SBV.Core.Concrete
import Data.SBV.Core.Symbolic
import Data.SBV.Core.SizedFloats

import Data.Ratio
import qualified Data.Text as T

import Data.SBV.Utils.Numeric (RoundingMode(..), divEucl, modEucl, {-fp2fp,-} fpIsEqualObjectH, fpIsNormalizedH, fpMaxH, fpMinH, fpRemH, fpRoundToIntegralH, floatToWord, doubleToWord, wordToFloat, wordToDouble)

import LibBF

--------------------------------------------------------------------------------
-- Basic constructors

-- | Boolean True.
svTrue :: SVal
svTrue = SVal KBool (Left trueCV)

-- | Boolean False.
svFalse :: SVal
svFalse = SVal KBool (Left falseCV)

-- | Convert from a Boolean.
svBool :: Bool -> SVal
svBool b = if b then svTrue else svFalse

-- | Convert from an Integer.
svInteger :: Kind -> Integer -> SVal
svInteger k n = SVal k (Left $! mkConstCV k n)

-- | Convert from a Float
svFloat :: Float -> SVal
svFloat f = SVal KFloat (Left $! CV KFloat (CFloat f))

-- | Convert from a Double
svDouble :: Double -> SVal
svDouble d = SVal KDouble (Left $! CV KDouble (CDouble d))

-- | Convert from a generalized floating point
svFloatingPoint :: FP -> SVal
svFloatingPoint f@(FP eb sb _) = SVal k (Left $! CV k (CFP f))
  where k  = KFP eb sb

-- | Convert from a rounding mode
svRoundingMode :: RoundingMode -> SVal
svRoundingMode s = SVal kRoundingMode $ Left $ CV kRoundingMode $ CADT (show s, [])

-- | Convert from a String
svString :: String -> SVal
svString s = SVal KString (Left $! CV KString (CString (checkedString s)))

-- | Convert from a Char
svChar :: Char -> SVal
svChar c = SVal KChar (Left $! CV KChar (CChar (checkedChar c)))

-- | Convert from a Rational
svReal :: Rational -> SVal
svReal d = SVal KReal (Left $! CV KReal (CAlgReal (fromRational d)))

--------------------------------------------------------------------------------
-- Basic destructors

-- | Extract a bool, by properly interpreting the integer stored.
svAsBool :: SVal -> Maybe Bool
svAsBool (SVal _ (Left cv)) = Just (cvToBool cv)
svAsBool _                  = Nothing

-- | Extract an integer from a concrete value.
svAsInteger :: SVal -> Maybe Integer
svAsInteger (SVal _ (Left (CV _ (CInteger n)))) = Just n
svAsInteger _                                   = Nothing

-- | Extract a float from a concrete value.
svAsFloat :: SVal -> Maybe Float
svAsFloat (SVal _ (Left (CV _ (CFloat f)))) = Just f
svAsFloat _ = Nothing

-- | Extract a double from a concrete value.
svAsDouble :: SVal -> Maybe Double
svAsDouble (SVal _ (Left (CV _ (CDouble d)))) = Just d
svAsDouble _ = Nothing

-- | Extract an t'FP' from a concrete value.
svAsFP :: SVal -> Maybe FP
svAsFP (SVal _ (Left (CV _ (CFP fp)))) = Just fp
svAsFP _ = Nothing

-- | Extract a rounding mode from an t'SVal'.
svAsRoundingMode :: SVal -> Maybe RoundingMode
svAsRoundingMode (SVal _ (Left cv)) = cvAsRoundingMode cv
svAsRoundingMode _ = Nothing

-- | Extract a rounding mode from a t'CV'.
cvAsRoundingMode :: CV -> Maybe RoundingMode
cvAsRoundingMode (CV k (CADT (s, [])))
  | k == kRoundingMode
  , mbMode <- s `lookup` [(show m, m) | m <- [minBound .. maxBound :: RoundingMode]]
  = mbMode
cvAsRoundingMode _
  = Nothing

-- | Grab the numerator of an SReal, if available
svNumerator :: SVal -> Maybe Integer
svNumerator (SVal KReal (Left (CV KReal (CAlgReal (AlgRational True r))))) = Just $ numerator r
svNumerator _                                                              = Nothing

-- | Grab the denominator of an SReal, if available
svDenominator :: SVal -> Maybe Integer
svDenominator (SVal KReal (Left (CV KReal (CAlgReal (AlgRational True r))))) = Just $ denominator r
svDenominator _                                                              = Nothing

-------------------------------------------------------------------------------------
-- | Constructing [x, y, .. z] and [x .. y]. Only works when all arguments are concrete and integral and the result is guaranteed finite
-- Note that the it isn't "obviously" clear why the following works; after all we're doing the construction over Integer's and mapping
-- it back to other types such as SIntN/SWordN. The reason is that the values we receive are guaranteed to be in their domains; and thus
-- the lifting to Integers preserves the bounds; and then going back is just fine. So, things like @[1, 5 .. 200] :: [SInt8]@ work just
-- fine (end evaluate to empty list), since we see @[1, 5 .. -56]@ in the @Integer@ domain. Also note the explicit check for @s /= f@
-- below to make sure we don't stutter and produce an infinite list.
svEnumFromThenTo :: SVal -> Maybe SVal -> SVal -> Maybe [SVal]
svEnumFromThenTo bf mbs bt
  | Just bs <- mbs, Just f <- svAsInteger bf, Just s <- svAsInteger bs, Just t <- svAsInteger bt, s /= f = Just $ map (svInteger (kindOf bf)) [f, s .. t]
  | Nothing <- mbs, Just f <- svAsInteger bf,                           Just t <- svAsInteger bt         = Just $ map (svInteger (kindOf bf)) [f    .. t]
  | True                                                                                                 = Nothing

-------------------------------------------------------------------------------------
-- Basic operations

-- | Addition.
svPlus :: SVal -> SVal -> SVal
svPlus x y
  | isConcreteZero x = y
  | isConcreteZero y = x
  | True             = liftSym2 (mkSymOp Plus) [rationalCheck] (+) (+) (+) (+) (+) (+) x y

-- | Multiplication.
svTimes :: SVal -> SVal -> SVal
svTimes x y
  | isConcreteZero x = x
  | isConcreteZero y = y
  | isConcreteOne x  = y
  | isConcreteOne y  = x
  | True             = liftSym2 (mkSymOp Times) [rationalCheck] (*) (*) (*) (*) (*) (*) x y

-- | Subtraction.
svMinus :: SVal -> SVal -> SVal
svMinus x y
  | isConcreteZero y = x
  | True             = liftSym2 (mkSymOp Minus) [rationalCheck] (-) (-) (-) (-) (-) (-) x y

-- | Unary minus. We handle arbitrary-FP's specially here, just for the negated literals.
svUNeg :: SVal -> SVal
svUNeg = liftSym1 (mkSymOp1 UNeg) negate negate negate negate negate negate

-- | Absolute value.
svAbs :: SVal -> SVal
svAbs = liftSym1 (mkSymOp1 Abs) abs abs abs abs abs abs

-- | Signum.
--
-- NB. The following "carefully" tests the number for == 0, as Float/Double's NaN and +/-0
-- cases would cause trouble with explicit equality tests.
svSignum :: SVal -> SVal
svSignum a
  | hasSign a = svIte (a `svGreaterThan` z) i
              $ svIte (a `svLessThan`    z) (svUNeg i) a
  | True      = svIte (a `svGreaterThan` z) i a
  where k = kindOf a
        z = SVal k $ Left $ mkConstCV k (0 :: Integer)
        i = SVal k $ Left $ mkConstCV k (1 :: Integer)

-- | Division. For bit-vectors and unbounded integers this is 'svQuot',
-- including its behavior on a zero divisor.
svDivide :: SVal -> SVal -> SVal
svDivide x y
  | isBounded x || isUnbounded x = svQuot x y
  | True                         = liftSym2 (mkSymOp Quot) [rationalCheck] (/) (noInt "divide") (/) (/) (/) (/) x y

-- | Divides predicate
svDivides :: Integer -> SVal -> SVal
svDivides n v
  | n <= 0 = error $ "svDivides: The first argument must be a strictly positive number, received: " ++ show n
  | True   = case v of
              SVal KUnbounded (Left (CV KUnbounded (CInteger val))) -> svBool (val `mod` n == 0)
              _                                                     -> SVal KBool $ Right $ cache c
  where c st = do sva <- svToSV st v
                  newExpr st KBool (SBVApp (Divides n) [sva])

-- | Exponentiation.
svExp :: SVal -> SVal -> SVal
svExp b e
  | Just x <- svAsInteger e
  = if x >= 0 then let go n v
                        | n == 0 = one
                        | even n =             go (n `div` 2) (svTimes v v)
                        | True   = svTimes v $ go (n `div` 2) (svTimes v v)
                   in  go x b
              else error $ "svExp: exponentiation: negative exponent: " ++ show x
  | not (isBounded e) || hasSign e
  = error $ "svExp: exponentiation only works with unsigned bounded symbolic exponents, kind: " ++ show (kindOf e)
  | True
  = prod $ zipWith (\use n -> svIte use n one)
                   (svBlastLE e)
                   (iterate (\x -> svTimes x x) b)
  where prod = foldr svTimes one
        one  = svInteger (kindOf b) 1

-- | Bit-blast: Little-endian. Assumes the input is a bit-vector or a floating point type.
svBlastLE :: SVal -> [SVal]
svBlastLE x = map (svTestBit x) [0 .. intSizeOf x - 1]

-- | Set a given bit at index
svSetBit :: SVal -> Int -> SVal
svSetBit x i = x `svOr` svInteger (kindOf x) (bit i :: Integer)

-- | Bit-blast: Big-endian. Assumes the input is a bit-vector or a floating point type.
svBlastBE :: SVal -> [SVal]
svBlastBE = reverse . svBlastLE

-- | Un-bit-blast from big-endian representation to a word of the right size.
-- The input is assumed to be unsigned.
svWordFromLE :: [SVal] -> SVal
svWordFromLE bs = go zero 0 bs
  where zero = svInteger (KBounded False (length bs)) 0
        go !acc _  []     = acc
        go !acc !i (x:xs) = go (svIte x (svSetBit acc i) acc) (i+1) xs

-- | Un-bit-blast from little-endian representation to a word of the right size.
-- The input is assumed to be unsigned.
svWordFromBE :: [SVal] -> SVal
svWordFromBE = svWordFromLE . reverse

-- | Add a constant value:
svAddConstant :: Integral a => SVal -> a -> SVal
svAddConstant x i = x `svPlus` svInteger (kindOf x) (fromIntegral i)

-- | Increment:
svIncrement :: SVal -> SVal
svIncrement x = svAddConstant x (1::Integer)

-- | Decrement:
svDecrement :: SVal -> SVal
svDecrement x = svAddConstant x (-1 :: Integer)

-- | Quotient: Overloaded operation whose meaning depends on the kind at which
-- it is used: For unbounded integers, it corresponds to the SMT-Lib
-- "div" operator ("Euclidean" division, which always has a
-- non-negative remainder). For unsigned bitvectors, it is "bvudiv";
-- and for signed bitvectors it is "bvsdiv", which rounds toward zero.
-- With a zero divisor, SMT-LIB gives an all-ones bit-vector unless the
-- dividend is negative, in which case it gives 1. For unbounded integers
-- the result is unspecified. 'Data.SBV.sQuot' returns zero in all these cases.
--
-- Note that despite the similarities in their names, the semantics of 'svQuot'
-- are different from those of the higher-level 'Data.SBV.sQuot' function when dealing
-- with unbounded integers. 'svQuot' implements Euclidean division (which
-- always has a non-negative remainder), whereas 'Data.SBV.sQuot' implements truncating
-- division (which may have a negative remainder).
svQuot :: SVal -> SVal -> SVal
svQuot x y
  | isBounded x && isConcreteOne y = x
  | True
  = liftSym2 (mkSymOp Quot) [nonzeroCheck | isUnbounded x]
             (noReal "quot") quot' (noFloat "quot") (noDouble "quot") (noFP "quot") (noRat "quot") x y
  where quot' a b | isUnbounded x = divEucl a b
                  | b == 0        = if a < 0 then 1 else -1
                  | True          = quot a b

-- | Remainder: Overloaded operation whose meaning depends on the kind at which
-- it is used: For unbounded integers, it corresponds to the SMT-Lib
-- "mod" operator ("Euclidean" modular division, which always has a
-- non-negative remainder). For unsigned bitvectors, it is "bvurem"; and for
-- signed bitvectors it is "bvsrem", which rounds toward zero (sign of
-- remainder matches that of @x@). With a zero divisor the remainder is
-- the dividend for bit-vectors and is unspecified for unbounded integers.
--
-- Note that despite the similarities in their names, the semantics of 'svRem'
-- are different from those of the higher-level 'Data.SBV.sRem' function when dealing
-- with unbounded integers. 'svRem' implements Euclidean modular division
-- (which always has a non-negative remainder), whereas 'Data.SBV.sRem' implements
-- truncating modular division (which may have a negative remainder).
svRem :: SVal -> SVal -> SVal
svRem x y
  | not isInteger && isConcreteZero x = x
  | not isInteger && isConcreteZero y = x
  | not isInteger && isConcreteOne  y = svInteger (kindOf x) 0
  | True
  = liftSym2 (mkSymOp Rem) [nonzeroCheck]
             (noReal "rem") rem' (noFloat "rem") (noDouble "rem") (noFP "rem") (noRat "rem") x y
  where
    isInteger = kindOf x == KUnbounded

    rem' a b | isInteger = modEucl a b
             | True      = rem a b

-- | Combination of 'svQuot' and 'svRem'
svQuotRem :: SVal -> SVal -> (SVal, SVal)
svQuotRem x y = (x `svQuot` y, x `svRem` y)

-- | Implication. Only for booleans.
svImplies :: SVal -> SVal -> SVal
svImplies a b
  | kindOf a == KBool, isConcreteZero a  = svTrue
  | any (\x -> kindOf x /= KBool) [a, b] = error $ "Data.SBV.svImplies: Unexpected arguments: " ++ show (a, kindOf a, b, kindOf b)
  | isConcreteOne a                      = b
  | True                                 = shortCircuit Implies a b

-- A Boolean operator demands the left operand even if the right one
-- determines the result. The left may simplify to a constant only after
-- translation, so check it again before recording any calls on the right.
shortCircuit :: Op -> SVal -> SVal -> SVal
shortCircuit op a b = SVal KBool $ Right $ cache $ \st -> do
    x <- svToSV st a
    case op of
      And     | x == falseSV -> pure falseSV
      Or      | x == trueSV  -> pure trueSV
      Implies | x == falseSV -> pure trueSV
      _ | x == trueSV || x == falseSV -> svToSV st b
        | True -> do
            y <- svToSV (underGuard st x (op /= Or)) b
            -- Termination checking and C scheduling use the expression
            -- graph. Dropping x here could leave only a guarded use of
            -- a shared call, hiding the fact that this use is strict.
            let canDropLeft = isNothing (parentState st) && not (stForCodeGen st)
            case op of
              And     | y == trueSV  || x == y -> pure x
                      | canDropLeft, y == falseSV -> pure falseSV
              Or      | y == falseSV || x == y -> pure x
                      | canDropLeft, y == trueSV -> pure trueSV
              Implies | canDropLeft, y == trueSV || x == y -> pure trueSV
              _ -> newExpr st KBool (SBVApp op [x, y])

-- The guard has already been evaluated. Extending the path with its SV
-- avoids replaying assertions in the guard itself under the new path.
underGuard :: State -> SV -> Bool -> State
underGuard st test positive = st `extendSValPathCondition` svAnd condition
  where value = SVal KBool (Right (cache (const (pure test))))
        condition | positive = value
                  | True     = svNot value

-- | Strong equality. Only matters on floats, where it says @NaN@ equals @NaN@ and @+0@ and @-0@ are different.
-- Otherwise equivalent to `svEqual`.
svStrongEqual :: SVal -> SVal -> SVal
svStrongEqual x y | isFloat x,  Just f1 <- getF x,  Just f2 <- getF y  = svBool $ f1 `fpIsEqualObjectH` f2
                  | isDouble x, Just f1 <- getD x,  Just f2 <- getD y  = svBool $ f1 `fpIsEqualObjectH` f2
                  | isFP x,     Just f1 <- getFP x, Just f2 <- getFP y = svBool $ f1 `fpIsEqualObjectH` f2
                  | isFloat x || isDouble x || isFP x                  = SVal KBool $ Right $ cache r
                  | True                                               = compareSV (Equal True) x y
  where getF (SVal _ (Left (CV _ (CFloat f)))) = Just f
        getF _                                 = Nothing

        getD (SVal _ (Left (CV _ (CDouble d)))) = Just d
        getD _                                  = Nothing

        getFP (SVal _ (Left (CV _ (CFP f))))    = Just f
        getFP _                                 = Nothing

        r st = do sx <- svToSV st x
                  sy <- svToSV st y
                  newExpr st KBool (SBVApp (IEEEFP FP_ObjEqual) [sx, sy])

-- Comparisons have to be careful in making sure we don't rely on CVal ord/eq instance.
compareSV :: Op -> SVal -> SVal -> SVal
compareSV op x y
  -- Make sure we don't get anything we can't handle or expect
  | op `notElem` [Equal True, Equal False, NotEqual, LessThan, GreaterThan, LessEq, GreaterEq]
  = error $ "Unexpected call to compareSV: "              ++ show (op, x, y)
  | kx /= ky
  = error $ "Mismatched kinds in call to compareSV:"      ++ show (op, x, kindOf x, kindOf y)
  | (isSet kx || isArray ky) && op `notElem` [Equal True, Equal False, NotEqual]
  = error $ "Unexpected Set/Array not-equal comparison: " ++ show (op, x, k)

  -- Boolean equality optimizations
  | k == KBool, Equal{} <- op,    SVal _ (Left xv) <- x, xv == trueCV  = y       -- true  .== y     --> y
  | k == KBool, Equal{} <- op,    SVal _ (Left yv) <- y, yv == trueCV  = x       -- x     .== true  --> x
  | k == KBool, Equal{} <- op,    SVal _ (Left xv) <- x, xv == falseCV = svNot y -- false .== y     --> svNot y
  | k == KBool, Equal{} <- op,    SVal _ (Left yv) <- y, yv == falseCV = svNot x -- x     .== false --> svNot x

  | k == KBool, op == NotEqual, SVal _ (Left xv) <- x, xv == trueCV  = svNot y   -- true  ./= y     --> svNot y
  | k == KBool, op == NotEqual, SVal _ (Left yv) <- y, yv == trueCV  = svNot x   -- x     ./= true  --> svNot x
  | k == KBool, op == NotEqual, SVal _ (Left xv) <- x, xv == falseCV = y         -- false ./= y     --> y
  | k == KBool, op == NotEqual, SVal _ (Left yv) <- y, yv == falseCV = x         -- x     ./= false --> x

  -- Comparison optimizations if one operand is min/max bit-vector
  | op == LessThan,    isConcreteMax x = svFalse   -- MAX <  _
  | op == LessThan,    isConcreteMin y = svFalse   -- _   <  MIN

  | op == GreaterThan, isConcreteMin x = svFalse   -- MIN >  _
  | op == GreaterThan, isConcreteMax y = svFalse   -- _   > MAX

  | op == LessEq,      isConcreteMin x = svTrue    -- MIN <= _
  | op == LessEq,      isConcreteMax y = svTrue    -- _   <= MAX

  | op == GreaterEq,   isConcreteMax x = svTrue    -- MAX >= _
  | op == GreaterEq,   isConcreteMin y = svTrue    -- _   >= MIN

  -- General constant folding, but be careful not to be too smart here.
  | SVal _ (Left xv) <- x, SVal _ (Left yv) <- y
  = case cCompare k op (cvVal xv) (cvVal yv) of
      Nothing -> -- An Ordering cannot express unordered IEEE comparisons.
                 -- Use the actual operator on floats and compare tuples field by field.
                 case (k, cvVal xv, cvVal yv) of
                    (KFloat,   CFloat  a, CFloat  b) -> svBool (a `cFPOp` b)
                    (KDouble,  CDouble a, CDouble b) -> svBool (a `cFPOp` b)
                    (KFP{}  ,  CFP     a, CFP     b) -> svBool (a `cFPOp` b)
                    (KList{}, CList{}, CList{})
                      | op == LessThan    -> svNot (svLexLess y x svTrue)
                      | op == GreaterThan -> svNot (svLexLess x y svTrue)
                      | op == LessEq      -> svLexLess x y svTrue
                      | op == GreaterEq   -> svLexLess y x svTrue
                    _                                -> symResult
      Just r  -> svBool $ case op of
                            Equal _     -> r == EQ
                            NotEqual    -> r /= EQ
                            LessThan    -> r == LT
                            GreaterThan -> r == GT
                            LessEq      -> r `elem` [EQ, LT]
                            GreaterEq   -> r `elem` [EQ, GT]
                            _           -> error $ "Unexpected call to compareSV: " ++ show (op, x, y)

   -- No constant folding opportunities, turn symbolic
   | True
   = symResult
   where kx = kindOf x
         ky = kindOf y
         k  = kx       -- only used after we ensured kx == ky

         -- Are there any floats embedded down from here? if so, we have to be careful due to presence of NaN
         safeEq =  op == Equal True       -- strong equality ok
                || isSomeKindOfFloat k    -- top level OK
                || not (containsFloats k) -- has floats somewhere: not ok

         -- GHC defines tuple (<=) as the negation of the reversed (<).
         -- With a NaN, both strict comparisons can be false. Equality of
         -- float fields also needs their own (.==), including in nested tuples.
         symResult
           | isList k, op `elem` [LessThan, GreaterThan, LessEq, GreaterEq]
           = unsupportedListOrder k
           | KTuple ks <- k, op == LessThan    = tupleLT ks x y
           | KTuple ks <- k, op == GreaterThan = tupleLT ks y x
           | KTuple ks <- k, op == LessEq      = svNot (tupleLT ks y x)
           | KTuple ks <- k, op == GreaterEq   = svNot (tupleLT ks x y)
           | KADT{} <- k, op == LessThan       = adtLT x y Nothing
           | KADT{} <- k, op == GreaterThan    = adtLT y x Nothing
           | KADT{} <- k, op == LessEq         = svNot (adtLT y x Nothing)
           | KADT{} <- k, op == GreaterEq      = svNot (adtLT x y Nothing)
           | safeEq                            = symResultSafe
           | KTuple ks <- k, op == Equal False = tupleEq ks x y
           | KTuple ks <- k, op == NotEqual    = svNot (tupleEq ks x y)
           | KADT n ps cs <- k, n `notElem` recursiveADTs defs
           , op == Equal False || op == NotEqual
           = let eq = adtEq (modelFieldKind defs . substituteADTVars n ps) cs x y
             in if op == NotEqual then svNot eq else eq
           | True                              = symResultFP

         defs = adtDefinitions k

         -- This will go down to SMTLib's =. So only use it if we're safe to do so!
         symResultSafe = SVal KBool $ Right $ cache res
          where res st = do svx :: SV <- svToSV st x
                            svy :: SV <- svToSV st y

                            if svx == svy && eqCheckIsObjectEq k
                               then case op of
                                       Equal{}     -> pure trueSV
                                       LessEq      -> pure trueSV
                                       GreaterEq   -> pure trueSV
                                       NotEqual    -> pure falseSV
                                       LessThan    -> pure falseSV
                                       GreaterThan -> pure falseSV
                                       _           -> error $ "Unexpected call to compareSV, equal SV case: " ++ show (op, svx)
                               else newExpr st KBool (SBVApp op [svx, svy])

         a `cFPOp` b = case op of
                         Equal False -> a == b
                         Equal True  -> a `fpIsEqualObjectH` b
                         NotEqual    -> a /= b
                         LessThan    -> a <  b
                         GreaterThan -> a >  b
                         LessEq      -> a <= b
                         GreaterEq   -> a >= b
                         _           -> error $ "Unexpected call to cFPOp: " ++ show op

         -- OK, we have a result that has floats embedded in it. So comparison is problematic.
         -- Certain subsets of this is supported elsewhere. Here, we simply bail out.
         symResultFP = error $ unlines $  [ ""
                                          , "*** Data.SBV: Unsupported complicated comparison:"
                                          , "***"
                                          , "***   Op  : " ++ show op
                                          , "***   Type: " ++ show k
                                          , "***"
                                          , "*** Due to the presence of NaN, comparisons over this type require"
                                          , "*** special support in SMTLib. And in general this can lead to"
                                          , "*** performance issues since the comparison is no longer a natively"
                                          , "*** supported operation in the logic."
                                          , "***"
                                          , "*** NB. If you want the semantics NaN == NaN, and +0 /= -0, then you can use .=== instead."
                                          , "***"
                                          ]
                                       ++ case alternative of
                                            Nothing -> ["*** Please report this as a feature request."]
                                            Just a  -> [ "*** For this case, please use: " ++ a
                                                       , "*** but beware of performance/decidability implications."
                                                       ]

              where alternative = case (op, k) of
                                    (Equal False, KList{}) -> Just "Data.SBV.List.listEq"
                                    (NotEqual,    KList{}) -> Just "sNot applied to Data.SBV.List.listEq"
                                    _                      -> Nothing

-- Compare two CVals; if we can. We're being conservative here and deferring to a symbolic result if we get something complicated.
cCompare :: Kind -> Op -> CVal -> CVal -> Maybe Ordering
cCompare k op x y =
    case (x, y) of

      (CFloat  a, CFloat  b) -> floatCmp a b
      (CDouble a, CDouble b) -> floatCmp a b
      (CFP     a, CFP     b) -> floatCmp a b

      -- Simple cases
      (CInteger  a, CInteger  b) -> Just $ a `compare` b
      (CRational a, CRational b) -> Just $ a `compare` b
      (CChar     a, CChar     b) -> Just $ a `compare` b
      (CString   a, CString   b) -> Just $ a `compare` b

      -- We can handle algreal, so long as they are exact-rationals
      (CAlgReal     a, CAlgReal  b) | isExactRational a && isExactRational b -> Just $ a `compare` b
                                    | True                                   -> Nothing

      -- Lists and tuples use lexicographic ordering
      (CList        a, CList b) -> case k of
                                     KList ke -> lexCmp (map (ke,) a) (map (ke,) b)
                                     _        -> error $ "cCompare: Unexpected kind in cCompare for List: " ++ show k

      (CTuple       a, CTuple b) | length a == length b -> case k of
                                                             KTuple ks | length ks == length a -> lexCmp (zip ks a) (zip ks b)
                                                             _                                 -> error "cCompare: Unexpected kind in cCompare for tuples"
                                 | True                 -> error $ "cCompare: Received tuples of differing size: " ++ show (op, length a, length b, k)

      -- Arrays and sets only support equality/inequality. And they have object-equality semantics. So
      -- if there are any floats or non-exact-rationals down in the index or element kinds, we bail
      (CSet a, CSet b)     | op `elem` [Equal True, Equal False, NotEqual]
                           , KSet ke <- k
                           -> case svSetEqual ke a b of
                                 Nothing    -> Nothing  -- We don't know
                                 Just True  -> Just EQ  -- They're equal
                                 Just False -> Just GT  -- Pick GT; so equality test will fail, inequality will pass
                           | True
                           -> error $ "cCompare: Received unexpected set comparison: " ++ show (op, k)

      (CArray a, CArray b) | op `elem` [Equal True, Equal False, NotEqual]
                           , KArray k1 k2 <- k
                           -> case svArrEqual k1 k2 a b of
                                Nothing    -> Nothing  -- We don't know
                                Just True  -> Just EQ  -- They're equal
                                Just False -> Just GT  -- Pick GT; so equality test will fail, inequality will pass
                           | True
                           -> error $ "cCompare: Received unexpected array comparison: " ++ show (op, k)


      -- Fold equality on full ADTs and ordering on enumerations.
      (CADT (s, fks), CADT (s', fks'))
         -> case k of
              -- Uninterpreted sorts. Distinct names in the model denote distinct elements. Only allow equality/inequality.
              KADT _ [] [] | op `elem` [Equal True, Equal False, NotEqual]
                           -> Just $ if s == s' then EQ else GT  -- Pick GT if different; so equality test will fail, inequality will pass
                           | True
                           -> unsupportedOrder k

              -- Enumerations. We do a straight comparison on the constructor index
              KADT _ _ cstrs | all (null . snd) cstrs
                             -> let cnms = map fst cstrs
                                in case (s `elemIndex` cnms, s' `elemIndex` cnms) of
                                     (Just i, Just j) -> Just (i `compare` j)
                                     r                -> error $ "cCompare: Unable to locate indexes for CADT: " ++ show (k, s, s', r)

              -- Delegate ordering to adtLT, including the surrounding lexicographic context.
              _ | op `notElem` [Equal True, Equal False, NotEqual]
                -> Nothing

                -- Different constructor
                | s /= s'
                -> Just GT -- Pick GT; so equality test will fail, inequality will pass

                -- Same constructor
                | map fst fks /= map fst fks'
                -> error $ "cCompare: Mismatching ADT field kinds in comparison: " ++ show (op, k, map fst fks, map fst fks')
                | True
                -> let fmatch    = zipWith (\(fk, v1) (_, v2) -> cCompare fk op v1 v2) fks fks'
                       undecided = any isNothing fmatch   -- Field comparison undecided
                       allEq     = all (== Just EQ) fmatch -- All fields Equal
                   in if undecided
                      then Nothing
                      else if allEq
                           then Just EQ
                           else -- all compared fine, but not all equal
                                Just GT -- Pick GT; so equality test will fail, inequality will pass

      -- Shouldn't happen:
      _ -> error $ unlines [ ""
                           , "*** Data.SBV.cCompare: Bug in SBV: Unhandled rank in comparison fallthru"
                           , "***"
                           , "***   Ranks Received: " ++ show (cvRank x, cvRank y, op)
                           , "***"
                           , "*** Please report this as a bug!"
                           ]
  where -- lexicographic
        lexCmp :: [(Kind, CVal)] -> [(Kind, CVal)] -> Maybe Ordering
        lexCmp []     []     = Just EQ
        lexCmp []     (_:_)  = Just LT
        lexCmp (_:_)  []     = Just GT
        lexCmp ((k1, a):as) ((k2, b):bs)
          | k1 == k2
          = case cCompare k1 op a b of
              Just EQ -> as `lexCmp` bs
              other   -> other
          | True
          = error $ "Mismatching kinds in lexicographic comparison: " ++ show (k1, k2)

        -- An equality test only inspects EQ. Resolve it here at the leaf,
        -- before lists, tuples or constructors combine the field results.
        -- An Ordering cannot express an unordered comparison involving NaN.
        floatCmp :: RealFloat a => a -> a -> Maybe Ordering
        floatCmp a b
          | op == Equal True                    = equality (fpIsEqualObjectH a b)
          | op == Equal False || op == NotEqual = equality (a == b)
          | isNaN a || isNaN b                  = Nothing
          | True                                = Just (compare a b)
          where equality e = Just $ if e then EQ else GT

        -- | Set equality. We return Nothing if the result is too complicated for us to concretely calculate.
        -- Why? Because the Eq instance of CVal is a bit iffy; it's designed to work as an index into maps, not as
        -- a means of checking this sort of equality
        svSetEqual :: Kind -> RCSet CVal -> RCSet CVal -> Maybe Bool
        svSetEqual ek sa sb
          | structural ek, RegularSet a    <- sa, RegularSet b    <- sb = Just $ a == b
          | structural ek, ComplementSet a <- sa, ComplementSet b <- sb = Just $ a == b
          | True                                                        = Nothing

        -- | Array equality. See above comments.
        svArrEqual :: Kind -> Kind -> ArrayModel CVal CVal -> ArrayModel CVal CVal -> Maybe Bool
        svArrEqual k1 k2 (ArrayModel asc1 def1) (ArrayModel asc2 def2)
         | not (structural k1 && eqCheckIsObjectEq k2)
         = Nothing
         | True
         = let -- Use of lookup is safe here, because we already made sure equality on keys is structural above
               -- Note that a key missing from one table maps to that table's default.
               valueAt asc def key = fromMaybe def (key `lookup` asc)

               -- Values can contain arrays themselves, so we compare them recursively, not structurally
               same v1 v2 = (== EQ) <$> cCompare k2 (Equal True) v1 v2

               allSame cmps
                 | Just False `elem` cmps = Just False
                 | all (== Just True) cmps = Just True
                 | True                    = Nothing

               keys      = nub (sort (map fst (asc1 ++ asc2)))
               keysMatch = allSame [same (valueAt asc1 def1 key) (valueAt asc2 def2 key) | key <- keys]
               defsMatch = same def1 def2

               -- Number of elements of the index type, if it's finite and we can count it
               size :: Maybe Integer
               size = case k1 of
                        KBool                       -> Just 2
                        KBounded _ n                -> Just (2 ^ n)
                        KADT _ [] cstrs
                          | not (null cstrs)
                          , all (null . snd) cstrs -> Just (genericLength cstrs)
                        _                           -> Nothing

               infinite = case k1 of
                            KUnbounded -> True
                            KRational  -> True
                            KString    -> True
                            KList{}    -> True
                            _          -> False

               -- The keys are distinct elements of the index type, so we can count them to see if they cover it.
               -- If they do, the defaults are never used. If they don't, some index maps to the defaults.
               nKeys     = genericLength keys
               complete  = size == Just nKeys
               uncovered = infinite || maybe False (nKeys <) size

           in case (keysMatch, defsMatch, complete) of
                (Just False, _         , _   ) -> Just False -- keys mismatch. Nothing else matters.
                (Just True,  Just True , _   ) -> Just True  -- keys match, def matches; so all is good. Complete doesn't matter.
                (Just True,  _         , True) -> Just True  -- keys match, and keys are complete, so defaults don't matter
                (_,          Just False, _   ) | uncovered
                                               -> Just False -- defaults differ, and some index maps to the defaults
                _                              -> Nothing    -- otherwise, we don't really know. So, remain symbolic.

        -- | Can we use the Eq instance of CVal for object equality on values of this kind? Not if there
        -- are floats (see 'eqCheckIsObjectEq'), and not if there are arrays or sets, since the same array or set
        -- can have different representations.
        structural :: Kind -> Bool
        structural ek = eqCheckIsObjectEq ek && not (containsArrayOrSet ek)

-- | Equality. This is SMT object equality.
svEqual :: SVal -> SVal -> SVal
svEqual = compareSV (Equal False)

-- | Inequality.
svNotEqual :: SVal -> SVal -> SVal
svNotEqual = compareSV NotEqual

-- | Less than.
svLessThan :: SVal -> SVal -> SVal
svLessThan = compareSV LessThan

-- | Greater than.
svGreaterThan :: SVal -> SVal -> SVal
svGreaterThan = compareSV GreaterThan

-- | Less than or equal to.
svLessEq :: SVal -> SVal -> SVal
svLessEq = compareSV LessEq

-- | Greater than or equal to.
svGreaterEq :: SVal -> SVal -> SVal
svGreaterEq = compareSV GreaterEq

-- | Bitwise and.
svAnd :: SVal -> SVal -> SVal
svAnd x y
  | isConcreteZero x  = x
  | isConcreteOnes x  = y
  | kindOf x == KBool = if isConcreteOne y then x else shortCircuit And x y
  | isConcreteZero y  = y
  | isConcreteOnes y  = x
  | True              = liftSym2 (mkSymOpSC opt And) [] (noReal ".&.") (.&.) (noFloat ".&.") (noDouble ".&.") (noFP ".&.") (noRat ".&") x y
  where opt a b | a == b = Just a
                | True   = Nothing

-- | Bitwise or.
svOr :: SVal -> SVal -> SVal
svOr x y
  | isConcreteZero x  = y
  | isConcreteOnes x  = x
  | kindOf x == KBool = if isConcreteZero y then x else shortCircuit Or x y
  | isConcreteZero y  = x
  | isConcreteOnes y  = y
  | True              = liftSym2 (mkSymOpSC opt Or) []
                       (noReal ".|.") (.|.) (noFloat ".|.") (noDouble ".|.") (noFP ".|.") (noRat ".|.") x y
  where opt a b | a == b = Just a
                | True   = Nothing

-- | Bitwise xor.
svXOr :: SVal -> SVal -> SVal
svXOr x y
  | isConcreteZero x = y
  | isConcreteOnes x = svNot y
  | isConcreteZero y = x
  | isConcreteOnes y = svNot x
  | True             = liftSym2 (mkSymOpSC opt XOr) []
                       (noReal "xor") xor (noFloat "xor") (noDouble "xor") (noFP "xor") (noRat "xor") x y
  where opt a b
          | a == b && swKind a == KBool = Just falseSV
          | a == falseSV                = Just b
          | b == falseSV                = Just a
          | True                        = Nothing

-- | Bitwise complement.
svNot :: SVal -> SVal
svNot = liftSym1 (mkSymOp1SC opt Not)
                 (noRealUnary "complement") complement
                 (noFloatUnary "complement") (noDoubleUnary "complement") (noFPUnary "complement") (noRatUnary "complement")
  where opt a
          | a == falseSV = Just trueSV
          | a == trueSV  = Just falseSV
          | True         = Nothing

-- | Shift left by a constant amount. Translates to the "bvshl"
-- operation in SMT-Lib.
--
-- NB. Haskell spec says the behavior is undefined if the shift amount
-- is negative. We arbitrarily return the value unchanged if this is the case.
svShl :: SVal -> Int -> SVal
svShl x i
  | i <= 0
  = x
  | isBounded x, i >= intSizeOf x
  = svInteger k 0
  | True
  = x `svShiftLeft` svInteger k (fromIntegral i)
  where k = kindOf x

-- | Shift right by a constant amount. Translates to either "bvlshr"
-- (logical shift right) or "bvashr" (arithmetic shift right) in
-- SMT-Lib, depending on whether @x@ is a signed bitvector.
--
-- NB. Haskell spec says the behavior is undefined if the shift amount
-- is negative. We arbitrarily return the value unchanged if this is the case.
svShr :: SVal -> Int -> SVal
svShr x i
  | i <= 0
  = x
  | isBounded x, i >= intSizeOf x
  = if not (hasSign x)
       then z
       else svIte (x `svLessThan` z) neg1 z
  | True
  = x `svShiftRight` svInteger k (fromIntegral i)
  where k    = kindOf x
        z    = svInteger k 0
        neg1 = svInteger k (-1)

-- | Rotate-left, by a constant.
--
-- NB. Haskell spec says the behavior is undefined if the shift amount
-- is negative. We arbitrarily return the value unchanged if this is the case.
svRol :: SVal -> Int -> SVal
svRol x i
  | i <= 0
  = x
  | True
  = case kindOf x of
           KBounded _ sz -> liftSym1 (mkSymOp1 (Rol (i `mod` sz)))
                                     (noRealUnary "rotateL") (rot True sz i)
                                     (noFloatUnary "rotateL") (noDoubleUnary "rotateL") (noFPUnary "rotateL") (noRatUnary "rotateL") x
           _ -> svShl x i   -- for unbounded Integers, rotateL is the same as shiftL in Haskell

-- | Rotate-right, by a constant.
--
-- NB. Haskell spec says the behavior is undefined if the shift amount
-- is negative. We arbitrarily return the value unchanged if this is the case.
svRor :: SVal -> Int -> SVal
svRor x i
  | i <= 0
  = x
  | True
  = case kindOf x of
      KBounded _ sz -> liftSym1 (mkSymOp1 (Ror (i `mod` sz)))
                                (noRealUnary "rotateR") (rot False sz i)
                                (noFloatUnary "rotateR") (noDoubleUnary "rotateR") (noFPUnary "rotateR") (noRatUnary "rotateR") x
      _ -> svShr x i   -- for unbounded integers, rotateR is the same as shiftR in Haskell

-- | Generic rotation. Since the underlying representation is just Integers, rotations has to be
-- careful on the bit-size.
rot :: Bool -> Int -> Int -> Integer -> Integer
rot toLeft sz amt x
  | sz < 2 = x
  | True   = norm x y' `shiftL` y  .|. norm (x `shiftR` y') y
  where (y, y') | toLeft = (amt `mod` sz, sz - y)
                | True   = (sz - y', amt `mod` sz)
        norm v s = v .&. ((1 `shiftL` s) - 1)

-- | Extract bit-sequences.
svExtract :: Int -> Int -> SVal -> SVal
svExtract i j x@(SVal (KBounded s _) _)
  | i < j
  = SVal k (Left $! CV k (CInteger 0))
  | SVal _ (Left (CV _ (CInteger v))) <- x
  = SVal k (Left $! normCV (CV k (CInteger (v `shiftR` j))))
  | True
  = SVal k (Right (cache y))
  where k = KBounded s (i - j + 1)
        y st = do sv <- svToSV st x
                  newExpr st k (SBVApp (Extract i j) [sv])
svExtract i j v@(SVal KFloat _)  = svExtract i j (svFloatAsSWord32  v)
svExtract i j v@(SVal KDouble _) = svExtract i j (svDoubleAsSWord64 v)
svExtract i j v@(SVal KFP{} _)   = svExtract i j (svFloatingPointAsSWord v)
svExtract _ _ _ = error "extract: non-bitvector/float type"

-- | Join two words, by concatenating
svJoin :: SVal -> SVal -> SVal
svJoin x@(SVal (KBounded s i) a) y@(SVal (KBounded s' j) b)
  | s /= s'
  = error $ "svJoin: received differently signed values: " ++ show (x, y)
  | i == 0 = y
  | j == 0 = x
  | Left (CV _ (CInteger m)) <- a, Left (CV _ (CInteger n)) <- b
  = let val
         | s -- signed, arithmetic doesn't work; blast and come back
         = let xbits = [m `testBit` xi | xi <- [0 .. i-1]]
               ybits = [n `testBit` yi | yi <- [0 .. j-1]]
               rbits = zip [0..] (ybits ++ xbits)
           in foldl' (\acc (idx, set) -> if set then setBit acc idx else acc) 0 rbits
         | True -- unsigned, go fast
         = m `shiftL` j .|. n
    in SVal k (Left $! normCV (CV k (CInteger val)))
  | True
  = SVal k (Right (cache z))
  where
    k = KBounded s (i + j)
    z st = do xsw <- svToSV st x
              ysw <- svToSV st y
              newExpr st k (SBVApp Join [xsw, ysw])
svJoin _ _ = error "svJoin: non-bitvector type"

-- | Zero-extend by given number of bits.
svZeroExtend :: Int -> SVal -> SVal
svZeroExtend = svExtend True ZeroExtend

-- | Sign-extend by given number of bits.
svSignExtend :: Int -> SVal -> SVal
svSignExtend = svExtend False SignExtend

svExtend :: Bool -> (Int -> Op) -> Int -> SVal -> SVal
svExtend isZeroExtend extender i x@(SVal (KBounded s sz) a)
  | i < 0
  = error $ "svExtend: Received negative extension amount: " ++ show i
  | i == 0
  = x
  | Left (CV _ (CInteger cv)) <- a
  = SVal k' (Left (normCV (CV k' (CInteger (replBit (not isZeroExtend && (cv `testBit` (sz-1))) cv)))))
  | True
  = SVal k' (Right (cache z))
  where k' = KBounded s (sz+i)
        z st = do xsw <- svToSV st x
                  newExpr st k' (SBVApp (extender i) [xsw])

        replBit :: Bool -> Integer -> Integer
        replBit b = go sz
          where stop = sz + i
                go k v | k == stop = v
                       | b         = go (k+1) (v `setBit`   k)
                       | True      = go (k+1) (v `clearBit` k)

svExtend _ _ _ _ = error "svExtend: non-bitvector type"

-- | If-then-else. This one will force branches.
svIte :: SVal -> SVal -> SVal -> SVal
svIte t a b = svSymbolicMerge (kindOf a) True t a b

-- | Lazy If-then-else. This one will delay forcing the branches unless it's really necessary.
svLazyIte :: Kind -> SVal -> SVal -> SVal -> SVal
svLazyIte k t a b = svSymbolicMerge k False t a b

-- | Merge two symbolic values, at kind @k@, possibly @force@'ing the branches to make
-- sure they do not evaluate to the same result.
svSymbolicMerge :: Kind -> Bool -> SVal -> SVal -> SVal -> SVal
svSymbolicMerge k force t a b
  | Just r <- svAsBool t
  = if r then a else b
  | force, rationalSBVCheck a b, sameResult a b
  = a
  | True
  = SVal k $ Right $ cache c
  where sameResult (SVal _ (Left c1)) (SVal _ (Left c2)) = c1 == c2
        sameResult _                  _                  = False

        c st = do swt <- svToSV st t
                  case () of
                    () | swt == trueSV  -> svToSV st a       -- these two cases should never be needed as we expect symbolicMerge to be
                    () | swt == falseSV -> svToSV st b       -- called with symbolic tests, but just in case..
                    () -> do {- It is tempting to record the choice of the test expression here as we branch down to the 'then' and 'else' branches. That is,
                                when we evaluate @a@, we can make use of the fact that the test expression is True, and similarly we can use the fact that it
                                is False when @b@ is evaluated. In certain cases this can cut down on symbolic simulation significantly, for instance if
                                repetitive decisions are made in a recursive loop. Unfortunately, the implementation of this idea is quite tricky, due to
                                our sharing based implementation. As the 'then' branch is evaluated, we will create many expressions that are likely going
                                to be "reused" when the 'else' branch is executed. But, it would be *dead wrong* to share those values, as they were "cached"
                                under the incorrect assumptions. To wit, consider the following:

                                   foo x y = ite (y .== 0) k (k+1)
                                     where k = ite (y .== 0) x (x+1)

                                When we reduce the 'then' branch of the first ite, we'd record the assumption that y is 0. But while reducing the 'then' branch, we'd
                                like to share @k@, which would evaluate (correctly) to @x@ under the given assumption. When we backtrack and evaluate the 'else'
                                branch of the first ite, we'd see @k@ is needed again, and we'd look it up from our sharing map to find (incorrectly) that its value
                                is @x@, which was stored there under the assumption that y was 0, which no longer holds. Clearly, this is unsound.

                                A sound implementation would have to precisely track which assumptions were active at the time expressions get shared. That is,
                                in the above example, we should record that the value of @k@ was cached under the assumption that @y@ is 0. While sound, this
                                approach unfortunately leads to significant loss of valid sharing when the value itself had nothing to do with the assumption itself.
                                To wit, consider:

                                   foo x y = ite (y .== 0) k (k+1)
                                     where k = x+5

                                If we tracked the assumptions, we would recompute @k@ twice, since the branch assumptions would differ. Clearly, there is no need to
                                re-compute @k@ in this case since its value is independent of @y@. Note that the whole SBV performance story is based on aggressive sharing,
                                and losing that would have other significant ramifications.

                                The "proper" solution would be to track, with each shared computation, precisely which assumptions it actually *depends* on, rather
                                than blindly recording all the assumptions present at that time. SBV's symbolic simulation engine clearly has all the info needed to do this
                                properly, but the implementation is not straightforward at all. For each subexpression, we would need to chase down its dependencies
                                transitively, which can require a lot of scanning of the generated program causing major slow-down; thus potentially defeating the
                                whole purpose of sharing in the first place.

                                Design choice: Keep it simple, and simply do not track the assumption at all. This will maximize sharing, at the cost of evaluating
                                unreachable branches. I think the simplicity is more important at this point than efficiency.

                                Also note that the user can avoid most such issues by properly combining if-then-else's with common conditions together. That is, the
                                first program above should be written like this:

                                  foo x y = ite (y .== 0) x (x+2)

                                In general, the following transformations should be done whenever possible:

                                  ite e1 (ite e1 e2 e3) e4  --> ite e1 e2 e4
                                  ite e1 e2 (ite e1 e3 e4)  --> ite e1 e2 e4

                                This is in accordance with the general rule-of-thumb stating conditionals should be avoided as much as possible. However, we might prefer
                                the following:

                                  ite e1 (f e2 e4) (f e3 e5) --> f (ite e1 e2 e3) (ite e1 e4 e5)

                                especially if this expression happens to be inside 'f's body itself (i.e., when f is recursive), since it reduces the number of
                                recursive calls. Clearly, programming with symbolic simulation in mind is another kind of beast altogether.
                             -}
                             (swa, swb) <- case rCheckedCache st of
                                             Just _  -> checkedBranches st swt a b
                                             Nothing -> (,) <$> svToSV (underGuard st swt True)  a
                                                            <*> svToSV (underGuard st swt False) b

                             -- merge, but simplify for certain boolean cases:
                             case () of
                               () | swa == swb                      -> pure swa                                       -- if t then a      else a     ==> a
                               () | swa == trueSV && swb == falseSV -> pure swt                                       -- if t then true   else false ==> t
                               () | swa == falseSV && swb == trueSV -> newExpr st k (SBVApp Not [swt])                -- if t then false  else true  ==> not t
                               () | swa == trueSV                   -> newExpr st k (SBVApp Or  [swt, swb])           -- if t then true   else b     ==> t OR b
                               () | swa == falseSV                  -> do swt' <- newExpr st KBool (SBVApp Not [swt])
                                                                          newExpr st k (SBVApp And [swt', swb])       -- if t then false  else b     ==> t' AND b
                               () | swb == trueSV                   -> do swt' <- newExpr st KBool (SBVApp Not [swt])
                                                                          newExpr st k (SBVApp Or [swt', swa])        -- if t then a      else true  ==> t' OR a
                               () | swb == falseSV                  -> newExpr st k (SBVApp And [swt, swa])           -- if t then a      else false ==> t AND a
                               ()                                   -> newExpr st k (SBVApp Ite [swt, swa, swb])

-- | Keep only choices reachable by a nonnegative index. In particular,
-- walking past this prefix can wrap a bounded index back to zero.
selectPrefix :: Kind -> [a] -> [a]
selectPrefix (KBounded False n) = genericTake ((2::Integer) ^ n)
selectPrefix (KBounded True  n) = genericTake ((2::Integer) ^ (n-1))
selectPrefix KUnbounded         = id
selectPrefix k                  = error $ "SBV.select: unsupported " ++ show k ++ " valued select/index expression"

-- | Total indexing operation. @svSelect xs default index@ is
-- intuitively the same as @xs !! index@, except it evaluates to
-- @default@ if @index@ overflows. Translates to SMT-Lib tables.
svSelect :: [SVal] -> SVal -> SVal -> SVal
svSelect xs err ind
  | SVal _ (Left c) <- ind =
    case cvVal c of
      CInteger i -> if i < 0 || i >= genericLength xs
                    then err
                    else xs `genericIndex` i
      _          -> error $ "SBV.select: unsupported " ++ show (kindOf ind) ++ " valued select/index expression"
svSelect xsOrig err ind = xs `seq` SVal kElt (Right (cache r))
  where
    kInd = kindOf ind
    kElt = kindOf err
    xs   = selectPrefix kInd xsOrig
    r st = do sws <- mapM (svToSV st) xs
              swe <- svToSV st err
              if all (== swe) sws  -- off-chance that all elts are the same
                 then pure swe
                 else do idx <- getTableIndex st kInd kElt sws
                         swi <- svToSV st ind
                         let len = length xs
                         -- NB. No need to worry here that the index
                         -- might be < 0; as the SMTLib translation
                         -- takes care of that automatically
                         newExpr st kElt (SBVApp (LkUp (idx, kInd, kElt, len) swi swe) [])

-- Change the sign of a bit-vector quantity. Fails if passed a non-bv
svChangeSign :: Bool -> SVal -> SVal
svChangeSign s x
  | not (isBounded x)       = error $ "Data.SBV." ++ nm ++ ": Received non bit-vector kind: " ++ show (kindOf x)
  | Just n <- svAsInteger x = svInteger k n
  | True                    = SVal k (Right (cache y))
  where
    nm = if s then "svSign" else "svUnsign"

    k = KBounded s (intSizeOf x)
    y st = do xsw <- svToSV st x
              newExpr st k (SBVApp (Extract (intSizeOf x - 1) 0) [xsw])

-- | Convert a symbolic bitvector from unsigned to signed.
svSign :: SVal -> SVal
svSign = svChangeSign True

-- | Convert a symbolic bitvector from signed to unsigned.
svUnsign :: SVal -> SVal
svUnsign = svChangeSign False

-- | Convert a symbolic bitvector from one integral kind to another.
svFromIntegral :: Kind -> SVal -> SVal
svFromIntegral kTo x
  | Just v <- svAsInteger x
  = svInteger kTo v
  | True
  = result
  where result = SVal kTo (Right (cache y))
        kFrom  = kindOf x
        y st   = do xsw <- svToSV st x
                    newExpr st kTo (SBVApp (KindCast kFrom kTo) [xsw])

-- | Create a NaN floating-point value of the given kind.
svFPNaN :: Kind -> SVal
svFPNaN k = SVal k $ Left $ fpConstCV k nan nan fpNaN
  where
    nan :: forall a. Floating a => a
    nan = 0/0

-- | Create an infinite floating-point value of the given kind. If the 'Bool'
-- argument is 'True', then use negative infinity; otherwise, use positive
-- infinity.
svFPInf :: Kind -> Bool -> SVal
svFPInf k neg = SVal k $ Left $ fpConstCV k signedInfinity signedInfinity (fpInf neg)
  where
    infinity :: forall a. Floating a => a
    infinity = 1/0

    signedInfinity :: forall a. Floating a => a
    signedInfinity = if neg then -infinity else infinity

-- | Create a signed zero value of the given kind. If the 'Bool' argument is
-- 'True', then use negative zero; otherwise, use positive zero.
svFPZero :: Kind -> Bool -> SVal
svFPZero k neg = SVal k $ Left $ fpConstCV k signedZero signedZero (fpZero neg)
  where
    signedZero :: forall a. Num a => a
    signedZero = if neg then -0 else 0

-- | Create a float-point value of the given kind from an 'Integer' literal.
svFPFromIntegerLit :: Kind -> Integer -> SVal
svFPFromIntegerLit k r = SVal k $ Left $ fpConstCV k (fromInteger r) (fromInteger r) (\eb sb -> fpFromInteger eb sb r)

-- | Create a float-point value of the given kind from a 'Rational' literal.
svFPFromRationalLit :: Kind -> Rational -> SVal
svFPFromRationalLit k r = SVal k $ Left $ fpConstCV k (fromRational r) (fromRational r) (\eb sb -> fpFromRational eb sb r)

-- | Is the given floating-point value a zero value?
svFPIsZero :: SVal -> SVal
svFPIsZero = liftFPPred (mkSymOp1 (IEEEFP FP_IsZero)) isZero isZero fpIsZero
  where
    isZero :: forall a. RealFloat a => a -> Bool
    isZero x = x == 0

-- | Is the given floating-point value infinite?
svFPIsInfinite :: SVal -> SVal
svFPIsInfinite = liftFPPred (mkSymOp1 (IEEEFP FP_IsInfinite)) isInfinite isInfinite fpIsInf

-- | Is the given floating-point value negative?
svFPIsNegative :: SVal -> SVal
svFPIsNegative = liftFPPred (mkSymOp1 (IEEEFP FP_IsNegative)) isNegative isNegative fpIsNeg
  where
    isNegative :: forall a. RealFloat a => a -> Bool
    isNegative x = x < 0 || isNegativeZero x

-- | Is the given floating-point value positive?
svFPIsPositive :: SVal -> SVal
svFPIsPositive = liftFPPred (mkSymOp1 (IEEEFP FP_IsPositive)) isPositive isPositive fpIsPos
  where
    isPositive :: forall a. RealFloat a => a -> Bool
    isPositive x = x >= 0 && not (isNegativeZero x)

-- | Is the given floating-point value a NaN value?
svFPIsNaN :: SVal -> SVal
svFPIsNaN = liftFPPred (mkSymOp1 (IEEEFP FP_IsNaN)) isNaN isNaN fpIsNaN

-- | Is the given floating-point value \"normal\"? That is, is the value not
-- zero, infinite, NaN, or subnormal?
svFPIsNormal :: SVal -> SVal
svFPIsNormal = liftFPPred (mkSymOp1 (IEEEFP FP_IsNormal)) fpIsNormalizedH fpIsNormalizedH fpIsNormal

-- | Is the given floating-point value subnormal (i.e., denormalized)?
svFPIsSubnormal :: SVal -> SVal
svFPIsSubnormal = liftFPPred (mkSymOp1 (IEEEFP FP_IsSubnormal)) isDenormalized isDenormalized fpIsSubnormal

-- | Floating-point addition.
svFPAdd :: SVal -- ^ Rounding mode
        -> SVal -> SVal -> SVal
svFPAdd = liftFPSymRM2 "add" (mkSymOp3 (IEEEFP FP_Add)) (+) (+) fpAdd

-- | Floating-point subtraction.
svFPSub :: SVal -- ^ Rounding mode
        -> SVal -> SVal -> SVal
svFPSub = liftFPSymRM2 "sub" (mkSymOp3 (IEEEFP FP_Sub)) (-) (-) fpSub

-- | Floating-point multiplication.
svFPMul :: SVal -- ^ Rounding mode
        -> SVal -> SVal -> SVal
svFPMul = liftFPSymRM2 "mul" (mkSymOp3 (IEEEFP FP_Mul)) (*) (*) fpMul

-- | Floating-point division.
svFPDiv :: SVal -- ^ Rounding mode
        -> SVal -> SVal -> SVal
svFPDiv = liftFPSymRM2 "div" (mkSymOp3 (IEEEFP FP_Div)) (/) (/) fpDiv

-- | Floating-point remainder.
svFPRem :: SVal -> SVal -> SVal
svFPRem = liftFPSym2 "rem" FP_Rem [] fpRemH fpRemH (fpRem RoundNearestTiesToEven)

-- | Floating-point minimum.
svFPMin :: SVal -> SVal -> SVal
svFPMin = liftFPSym2 "min" FP_Min [minMaxDefined] fpMinH fpMinH fpMin

-- | Floating-point maximum.
svFPMax :: SVal -> SVal -> SVal
svFPMax = liftFPSym2 "max" FP_Max [minMaxDefined] fpMaxH fpMaxH fpMax

-- SMT-LIB leaves the sign of min/max of opposite zeros unspecified.
minMaxDefined :: CV -> CV -> Bool
minMaxDefined a b = case (cvVal a, cvVal b) of
                      (CFloat  x, CFloat  y) -> defined x y
                      (CDouble x, CDouble y) -> defined x y
                      (CFP     x, CFP     y) -> defined x y
                      _                      -> True  -- Let mapCV2 diagnose invalid operands.
  where defined x y = isNegativeZero x == isNegativeZero y || x /= y

-- | Floating-point fused-multiply-add (FMA).

-- Note that this operation is defined somewhat unusually because Haskell lacks
-- a native FMA operation to use for concrete evaluation of 'Float's and
-- 'Double's. See https://github.com/LeventErkok/sbv/issues/777 for more
-- discussion. As such, concrete FMA evaluation is done via t'FP' values.
svFPFMA :: SVal -- ^ Rounding mode
        -> SVal -> SVal -> SVal -> SVal
svFPFMA (svAsRoundingMode -> Just rm) (SVal k (Left a)) (SVal _ (Left b)) (SVal _ (Left c)) =
  SVal k $ Left $ viaFP k $ fpFMA rm (cvToFP a) (cvToFP b) (cvToFP c)
svFPFMA rm a@(SVal k _) b c = SVal k $ Right $ cache ca
   where ca st = do svrm <- svToSV st rm
                    sva <- svToSV st a
                    svb <- svToSV st b
                    svc <- svToSV st c
                    newExpr st k (SBVApp (IEEEFP FP_FMA) [svrm, sva, svb, svc])

-- | Floating-point absolute value.
svFPAbs :: SVal -> SVal
svFPAbs = liftFPSym1 "abs" (mkSymOp1 (IEEEFP FP_Abs)) abs abs fpAbs

-- | Floating-point negation.
svFPNeg :: SVal -> SVal
svFPNeg = liftFPSym1 "negate" (mkSymOp1 (IEEEFP FP_Neg)) negate negate fpNeg

-- | Round the given floating-point value to the nearest integer (represented
-- as a float with a zero decimal component) using the given rounding mode.
svFPRoundToIntegral :: SVal -- ^ Rounding mode
                    -> SVal -> SVal
svFPRoundToIntegral = liftFPSymRM1 "roundToIntegral" (mkSymOp (IEEEFP FP_RoundToIntegral)) fpRoundToIntegralH fpRoundToIntegralH fpRoundInt

-- | Floating-point square root.
svFPSqrt :: SVal -- ^ Rounding mode
         -> SVal -> SVal
svFPSqrt = liftFPSymRM1 "sqrt" (mkSymOp (IEEEFP FP_Sqrt)) sqrt sqrt fpSqrt

-- | Cast an t'FP' value to a t'CV' of the given floating-point 'Kind' using the
-- given 'RoundingMode'. This will error if given a non-floating-point 'Kind'.
cvCastFromFP :: Kind -> RoundingMode -> FP -> CV
cvCastFromFP kindTo rm fp =
  fpConstCV
    kindTo
    (fpToFloat rm (fpRoundFloat 8 24 rm fp))
    (fpToDouble rm (fpRoundFloat 11 53 rm fp))
    (\eb sb -> fpRoundFloat eb sb rm fp)

-- | Cast a 'Rational' value to a t'CV' of the given floating-point 'Kind'. This
-- will error if given a non-floating-point 'Kind'.
cvCastFromRational :: Kind -> Rational -> CV
cvCastFromRational kindTo r =
  fpConstCV
    kindTo
    (fromRational r)
    (fromRational r)
    (\eb sb -> fpFromRational eb sb r)

-- | Convert a floating-point t'CV' to an t'FP' value of the same precision. This will error
-- if the t'CV' is not a floating-point value.
cvToFP :: CV -> FP
cvToFP = cvalToFP . cvVal

-- | Convert the result of an t'FP' computation back to a t'CV' of the given floating-point 'Kind'.
-- This is used for concrete evaluation of 'Float' and 'Double' operations that Haskell does not support
-- natively, by doing the computation over t'FP' values of the same precision. Since the result is
-- exactly representable, the rounding mode used in the conversion is irrelevant.
viaFP :: Kind -> FP -> CV
viaFP k = cvCastFromFP k RoundNearestTiesToEven

-- | Convert a 'CVal' to an t'FP' value of the appropriate size. This will error
-- if the 'CVal' is not a floating-point value.
cvalToFP :: CVal -> FP
cvalToFP (CFloat f) = fpFromFloat 8 24 f
cvalToFP (CDouble d) = fpFromDouble 11 53 d
cvalToFP (CFP fp) = fp
cvalToFP _ = error "cvalToFP: non-float value"

-- | Convert a value to a floating-point value. The type being converted from
-- must be one of 'KFloat', 'KDouble', 'KFP', 'KBounded', 'KUnbounded', or
-- 'KReal'.
--
-- Note that converting from a 'KBounded' value returns a float with the same
-- numeric value as the input bitvector. For a conversion that returns a float
-- with the same bit pattern as the input bitvector, see 'svSWord32AsFloat',
-- 'svSWord64AsDouble', and 'svSWordAsFloatingPoint'.
svCastToFP :: Kind -- ^ The kind to cast to. Must be a floating-point kind.
           -> SVal -- ^ Rounding mode
           -> SVal -- ^ The value to be casted.
           -> SVal
svCastToFP kindTo (svAsRoundingMode -> Just rm) x@(SVal kindFrom (Left (CV _ x')))
  | kindFrom == kindTo
  = x

  | KFloat {} <- kindFrom
  = fpCastFromFloat
  | KDouble {} <- kindFrom
  = fpCastFromFloat
  | KFP {} <- kindFrom
  = fpCastFromFloat

  | RoundNearestTiesToEven <- rm
  , KBounded {} <- kindFrom
  , CInteger w <- x'
  = fpCastFromIntegral w
  | RoundNearestTiesToEven <- rm
  , KUnbounded {} <- kindFrom
  , CInteger i <- x'
  = fpCastFromIntegral i

  | RoundNearestTiesToEven <- rm
  , CAlgReal r <- x'
  , isExactRational r
  = SVal kindTo $ Left $ cvCastFromRational kindTo $ toRational r
  where fpCastFromFloat :: SVal
        fpCastFromFloat = SVal kindTo $ Left $ cvCastFromFP kindTo rm $ cvalToFP x'

        fpCastFromIntegral :: forall a. Integral a => a -> SVal
        fpCastFromIntegral =
          SVal kindTo . Left . cvCastFromRational kindTo . fromIntegral
svCastToFP kindTo rm x@(SVal kindFrom _)
  = SVal kindTo $ Right $ cache y
  where y st = do svrm <- svToSV st rm
                  svx <- svToSV st x
                  mkSymOp (IEEEFP (FP_Cast kindFrom kindTo svrm)) st kindTo svrm svx

-- | Convert a floating-point value to a value of a different type. The type to
-- convert to must be one of 'KFloat', 'KDouble', 'KFP', 'KBounded',
-- 'KUnbounded', or 'KReal'.
--
-- Note that converting to 'KBounded' returns a bitvector with the same numeric
-- value as the input float (appropriately rounded). For a lossless conversion
-- that returns a bitvector with the same bit pattern as the input float, see
-- 'svFloatAsSWord32', 'svDoubleAsSWord64', and 'svFloatingPointAsSWord'.
svCastFromFP :: Kind -- ^ The kind to cast to.
             -> SVal -- ^ Rounding mode
             -> SVal -- ^ The value to be casted. Must be a floating-point value.
             -> SVal
svCastFromFP kindTo (svAsRoundingMode -> Just rm) x@(SVal kindFrom (Left (CV _ x')))
  | kindFrom == kindTo
  = x

  | KFloat {} <- kindTo
  = fpCastToFloat
  | KDouble {} <- kindTo
  = fpCastToFloat
  | KFP {} <- kindTo
  = fpCastToFloat
  -- No constant-folding for KBounded, KUnbounded, or KReal, as each of these
  -- conversions are partial. Rather than painstakingly check which inputs are
  -- valid, we simply defer to the underlying SMT-LIB operations.
  where fpCastToFloat :: SVal
        fpCastToFloat = SVal kindTo $ Left $ cvCastFromFP kindTo rm $ cvalToFP x'
svCastFromFP kindTo rm x@(SVal kindFrom _)
  = SVal kindTo $ Right $ cache y
  where y st = do svrm <- svToSV st rm
                  svx <- svToSV st x
                  mkSymOp (IEEEFP (FP_Cast kindFrom kindTo svrm)) st kindTo svrm svx

--------------------------------------------------------------------------------
-- Derived operations

-- | Convert an SVal from kind Bool to an unsigned bitvector of size 1.
svToWord1 :: SVal -> SVal
svToWord1 b = svSymbolicMerge k True b (svInteger k 1) (svInteger k 0)
  where k = KBounded False 1

-- | Convert an SVal from a bitvector of size 1 (signed or unsigned) to kind Bool.
svFromWord1 :: SVal -> SVal
svFromWord1 x = svNotEqual x (svInteger k 0)
  where k = kindOf x

-- | Test the value of a bit. Note that we do an extract here
-- as opposed to masking and checking against zero, as we found
-- extraction to be much faster with large bit-vectors.
svTestBit :: SVal -> Int -> SVal
svTestBit x i
  | i < intSizeOf x = svFromWord1 (svExtract i i x)
  | True            = svFalse

-- | Generalization of 'svShl', where the shift-amount is symbolic.
svShiftLeft :: SVal -> SVal -> SVal
svShiftLeft = svShift True

-- | Generalization of 'svShr', where the shift-amount is symbolic.
--
-- NB. If the shiftee is signed, then this is an arithmetic shift;
-- otherwise it's logical.
svShiftRight :: SVal -> SVal -> SVal
svShiftRight = svShift False

-- | Generic shifting of bounded quantities. The shift amount must be non-negative and within the bounds of the argument
-- for bit vectors. For negative shift amounts, the result is returned unchanged. For overshifts, left-shift produces 0,
-- right shift produces 0 or -1 depending on the result being signed.
svShift :: Bool -> SVal -> SVal -> SVal
svShift toLeft x i
  | Just r <- constFoldValue
  = r
  | cannotOverShift
  = svIte (i `svLessThan` svInteger ki 0)                                         -- Negative shift, no change
          x
          regularShiftValue
  | True
  = svIte (i `svLessThan` svInteger ki 0)                                         -- Negative shift, no change
          x
          $ svIte (i `svGreaterEq` svInteger ki (fromIntegral (intSizeOf x)))     -- Overshift, by at least the bit-width of x
                  overShiftValue
                  regularShiftValue

  where nm | toLeft = "shiftLeft"
           | True   = "shiftRight"

        kx = kindOf x
        ki = kindOf i

        -- Constant fold the result if possible. If either quantity is unbounded, then we only support constants
        -- as there's no easy/meaningful way to map this combo to SMTLib. Should be rarely needed, if ever!
        -- We also perform basic sanity check here so that if we go past here, we know we have bitvectors only.
        constFoldValue
          | Just 0 <- svAsInteger i
          = Just x

          | Just 0 <- svAsInteger x
          = Just x

          | Just xv <- svAsInteger x, Just iv <- svAsInteger i
          = Just $ svInteger kx (xv `opC` shiftAmount iv)

          | isUnbounded x || isUnbounded i
          = bailOut $ "Not yet implemented unbounded/non-constants shifts for " ++ show (kx, ki) ++ ", please file a request!"

          | not (isBounded x && isBounded i)
          = bailOut $ "Unexpected kinds: " ++ show (kx, ki)

          | True
          = Nothing

          where bailOut m = error $ "SBV." ++ nm ++ ": " ++ m

                opC | toLeft = shiftL
                    | True   = shiftR

                -- Clamp bit-vector shifts before narrowing the amount to an Int.
                shiftAmount iv
                  | iv <= 0                             = 0
                  | isBounded x                         = fromInteger (min iv (fromIntegral (intSizeOf x)))
                  | iv > fromIntegral (maxBound :: Int) = bailOut $ "Unsupported constant unbounded shift with amount: " ++ show iv
                  | True                                = fromInteger iv

        -- Overshift is not possible if the bit-size of x won't even fit into the bit-vector size
        -- of i. Note that this is a *necessary* check, Consider for instance if we're shifting a
        -- 32-bit value using a 1-bit shift amount (which can happen if the value is 1 with minimal
        -- shift widths). We would compare 1 >= 32, but stuffing 32 into bit-vector of size 1 would
        -- overflow. See http://github.com/LeventErkok/sbv/issues/323 for this case. Thus, we
        -- make sure that the bit-vector would fit as a value.
        cannotOverShift = maxRepresentable <= fromIntegral (intSizeOf x)
          where maxRepresentable :: Integer
                maxRepresentable
                  | hasSign i = bit (intSizeOf i - 1) - 1
                  | True      = bit (intSizeOf i    ) - 1

        -- An overshift occurs if we're shifting by more than or equal to the bit-width of x
        --     For shift-left: this value is always 0
        --     For shift-right:
        --        If x is unsigned: 0
        --        If x is signed and is less than 0, then -1 else 0
        overShiftValue | toLeft    = zx
                       | hasSign x = svIte (x `svLessThan` zx) neg1 zx
                       | True      = zx
          where zx   = svInteger kx 0
                neg1 = svInteger kx (-1)

        -- Regular shift, we know that the shift value fits into the bit-width of x, since it's between 0 and sizeOf x. So, we can just
        -- turn it into a properly sized argument and ship it to SMTLib
        regularShiftValue = SVal kx $ Right $ cache result
           where result st = do sw1 <- svToSV st x
                                sw2 <- svToSV st i

                                let op | toLeft = Shl
                                       | True   = Shr

                                adjustedShift <- if kx == ki
                                                 then pure sw2
                                                 else newExpr st kx (SBVApp (KindCast ki kx) [sw2])

                                newExpr st kx (SBVApp op [sw1, adjustedShift])

-- | A variant of 'svRotateLeft' that uses a barrel-rotate design, which can lead to
-- better verification code. Only works when both arguments are finite and the second
-- argument is unsigned.
svBarrelRotateLeft :: SVal -> SVal -> SVal
svBarrelRotateLeft x i
  | not (isBounded x && isBounded i && not (hasSign i))
  = error $ "Data.SBV.Dynamic.svBarrelRotateLeft: Arguments must be bounded with second argument unsigned. Received: " ++ show (x, i)
  | Just iv <- svAsInteger i
  = svRol x $ fromIntegral (iv `rem` fromIntegral (intSizeOf x))
  | True
  = barrelRotate svRol x i

-- | A variant of 'svRotateLeft' that uses a barrel-rotate design, which can lead to
-- better verification code. Only works when both arguments are finite and the second
-- argument is unsigned.
svBarrelRotateRight :: SVal -> SVal -> SVal
svBarrelRotateRight x i
  | not (isBounded x && isBounded i && not (hasSign i))
  = error $ "Data.SBV.Dynamic.svBarrelRotateRight: Arguments must be bounded with second argument unsigned. Received: " ++ show (x, i)
  | Just iv <- svAsInteger i
  = svRor x $ fromIntegral (iv `rem` fromIntegral (intSizeOf x))
  | True
  = barrelRotate svRor x i

-- Barrel rotation, by bit-blasting the argument:
barrelRotate :: (SVal -> Int -> SVal) -> SVal -> SVal -> SVal
barrelRotate f a c = loop blasted a
  where loop :: [(SVal, Integer)] -> SVal -> SVal
        loop []              acc = acc
        loop ((b, v) : rest) acc = loop rest (svIte b (f acc (fromInteger v)) acc)

        sa = toInteger $ intSizeOf a
        n  = svInteger (kindOf c) sa

        -- Reduce by the modulus amount, we need not care about the
        -- any part larger than the value of the bit-size of the
        -- argument as it is identity for rotations. Note that if the
        -- count is too narrow to hold the bit-size itself, then it is
        -- always less than the bit-size and there is nothing to reduce.
        -- (And we must not: The bit-size would wrap around in the type of the count.)
        reducedC
          | sa >= 2 ^ intSizeOf c = c
          | True                  = c `svRem` n

        -- blast little-endian, and zip with bit-position
        blasted = takeWhile significant $ zip (svBlastLE reducedC) [2^i | i <- [(0::Integer)..]]

        -- Any term whose bit-position is larger than our input size
        -- is insignificant, since the reduction would've put 0's in those
        -- bits. For instance, if a is 32 bits, and c is 5 bits, then we
        -- need not look at any position i s.t. 2^i > 32
        significant (_, pos) = pos < sa

-- | Generalization of 'svRol', where the rotation amount is symbolic.
-- If the first argument is not bounded, then the this is the same as shift.
svRotateLeft :: SVal -> SVal -> SVal
svRotateLeft = svRotate svShiftLeft svRor svRol

-- | Generalization of 'svRor', where the rotation amount is symbolic.
-- If the first argument is not bounded, then the this is the same as shift.
svRotateRight :: SVal -> SVal -> SVal
svRotateRight = svRotate svShiftRight svRol svRor

-- | Common implementation for rotations. This is more complicated than it might first seem, since SMTLib does
-- not allow for non-constant rotation amounts, and only defines rotations for bit-vectors. In SBV, we support
-- both finite/infinite combos, and also non-constant (i.e., symbolic) rotations. Furthermore, if the rotation
-- amount is negative, then the direction of the rotation is reversed.
--
--   Case 1. Infinite x. In this case, we call unbounded-shifter, since you can't rotate an unbounded integer value.
--                       This is the Haskell semantics for rotates.
--   Case 2. Finite x.
--           Case 2.1. Infinite i, or finite i but i can contain a value > |x|. In this case, wrap-around can happen,
--                     so we reduce by the size of |x|.
--           Case 2.2. Finite i, and it can't contain a value > |x|. In this case, no reduction is needed.
svRotate :: (SVal -> SVal -> SVal) -> (SVal -> Int -> SVal) -> (SVal -> Int -> SVal) -> SVal -> SVal -> SVal
svRotate unboundedShifter opRot curRot x i
  | not (isBounded x)
  = unboundedShifter x i
  | True
  = svSelect table (svInteger (kindOf x) 0) curRotate
 where sx = intSizeOf x
       si = intSizeOf i

       -- Is it the case that this rotation can never "wrap-around?" This happens if
       -- i is bounded and the max rotation it can represent is less than the bit-size of the input
       noWrapAround :: Bool
       noWrapAround = isBounded i && maxRotate <= toInteger sx
         where maxRotate :: Integer
               maxRotate
                 | hasSign i = 2^(si-1)
                 | True      = 2^si-1

       ifNegRotate = svIte (svLessThan i (svInteger (kindOf i) 0))

       -- the lookup table has sx entries if index can wrap-around. Otherwise it is just as wide as it needs to be.
       table :: [SVal]
       table = map rotK vals
         where rotK k = ifNegRotate (x `opRot` k) (x `curRot` k)
               vals | noWrapAround = if hasSign i
                                        then -- If signed then bit (si-1) is the max abs value. (consider 3 bits, [-4..3] is the range)
                                             [0 .. bit (si - 1)]
                                        else [0 .. bit si  - 1]
                    | True  -- If wrap-around can happen, then compute all rotations up to |x|
                    = [0 .. sx - 1]

       -- What's the current rotation amount? Here we change the type of the
       -- index to make it one bit larger if the index is signed, since otherwise
       -- we run into (-(-1)) = -1 problem. See https://github.com/LeventErkok/sbv/issues/673#issuecomment-1782296700
       -- Note that curRotate is always non-negative: It is the magnitude of the rotation amount, the
       -- direction is picked by the entries of the table.
       curRotate :: SVal
       curRotate
         | noWrapAround = i'
         | True         = i' `svRem` n

         where i' | hasSign i && isBounded i = toWord $ svAbs $ enlarge i
                  | hasSign i                = ifNegRotate (svUNeg i) i
                  | True                     = i

               -- Make sure sx can fit into this many bits
               si' = (si + 1) `max` bitsNeeded sx

               enlarge
                 | isBounded i = svFromIntegral (KBounded True  si')  -- Increase bit size
                 | True        = id
               toWord
                 | isBounded i = svFromIntegral (KBounded False si')  -- Treat as word, after call to svAbs above
                 | True        = id

               n = svInteger (kindOf i') (toInteger sx)

               bitsNeeded :: Int -> Int
               bitsNeeded = go 0
                 where go s 0 = s
                       go s v = let s' = s + 1 in s' `seq` go s' (v `shiftR` 1)

--------------------------------------------------------------------------------
-- | Overflow detection.
svMkOverflow1 :: OvOp -> SVal -> SVal
svMkOverflow1 o (SVal k (Left x)) | Just r <- cvOverflow o k [x] = svBool r
svMkOverflow1 o x = SVal KBool (Right (cache r))
    where r st = do sx <- svToSV st x
                    newExpr st KBool $ SBVApp (OverflowOp o) [sx]

svMkOverflow2 :: OvOp -> SVal -> SVal -> SVal
svMkOverflow2 o (SVal k (Left x)) (SVal _ (Left y)) | Just r <- cvOverflow o k [x, y] = svBool r
svMkOverflow2 o x y = SVal KBool (Right (cache r))
    where r st = do sx <- svToSV st x
                    sy <- svToSV st y
                    newExpr st KBool $ SBVApp (OverflowOp o) [sx, sy]

-- | Concretely determine if an overflow occurs, by computing the result over unbounded
-- integers and checking that it's within the bounds of an n-bit word. Following SMTLib, the
-- signedness is determined by the operation, not by the kind of the arguments: The arguments
-- are reinterpreted as signed or unsigned values of the same bits as needed.
cvOverflow :: OvOp -> Kind -> [CV] -> Maybe Bool
cvOverflow o k args = case (k, map cvVal args) of
                        (KBounded _ n, [CInteger a])             | n > 0 -> unary  n (as n a)
                        (KBounded _ n, [CInteger a, CInteger b]) | n > 0 -> binary n (as n a) (as n b)
                        _                                                -> Nothing
  where signed = case o of
                   PlusOv s -> s
                   SubOv  s -> s
                   MulOv  s -> s
                   DivOv    -> True
                   NegOv    -> True

        -- Interpret the bits of the value as signed/unsigned, as required by the operation
        as n v
          | signed, v >= 2 ^ (n-1) = v - 2 ^ n
          | not signed, v < 0      = v + 2 ^ n
          | True                   = v

        minB, maxB :: Int -> Integer
        minB n = if signed then -(2 ^ (n-1))   else 0
        maxB n = if signed then 2 ^ (n-1) - 1 else 2 ^ n - 1

        outside n v = v < minB n || v > maxB n

        unary n a = case o of
                      NegOv -> Just $ a == minB n
                      _     -> Nothing

        binary n a b = case o of
                         PlusOv _ -> Just $ outside n (a + b)
                         SubOv  _ -> Just $ outside n (a - b)
                         MulOv  _ -> Just $ outside n (a * b)
                         DivOv    -> Just $ a == minB n && b == -1
                         NegOv    -> Nothing

--------------------------------------------------------------------------------
-- Utility functions

liftSym1 :: (State -> Kind -> SV -> IO SV) -> (AlgReal  -> AlgReal)
                                           -> (Integer  -> Integer)
                                           -> (Float    -> Float)
                                           -> (Double   -> Double)
                                           -> (FP       -> FP)
                                           -> (Rational -> Rational)
                                           -> SVal      -> SVal
liftSym1 _   opCR opCI opCF opCD opFP opRA   (SVal k (Left a))
  | isExactRationalIfReal a = SVal k . Left $! mapCV opCR opCI opCF opCD opFP opRA a
liftSym1 opS _    _    _    _    _    _    a@(SVal k _)        = SVal k $ Right $ cache c
   where c st = do sva <- svToSV st a
                   opS st k sva

{- A note on constant folding.

There are cases where we miss out on certain constant foldings. On May 8 2018, Matt Peddie pointed this
out, as the C code he was getting had redundancies. I was aware that could be missing constant foldings
due to missed out optimizations, or some other code snafu, but till Matt pointed it out I haven't realized
that we could be hiding constants inside an if-then-else. The example is:

     proveWith z3{verbose=True} $ \x -> 0 .< ite (x .== (x::SWord8)) 1 (2::SWord8)

If you try this, you'll see that it generates (shortened):

    (define-fun s1 () (_ BitVec 8) #x00)
    (define-fun s2 () (_ BitVec 8) #x01)
    (define-fun s3 () Bool (bvult s1 s2))

But clearly we have all the info for s3 to be computed! The issue here is that the reduction of @x .== x@ to @true@
happens after we start computing the if-then-else, hence we are already committed to an SV at that point. The call
to ite eventually recognizes this, but at that point it picks up the now constants from SV's, missing the constant
folding opportunity.

We can fix this, by looking up the constants table in liftSV2, along the lines of:


    liftSV2 :: (CV -> CV -> Bool) -> (CV -> CV -> CV) -> (State -> Kind -> SV -> SV -> IO SV) -> Kind -> SVal -> SVal -> Cached SV
    liftSV2 okCV opCV opS k a b = cache c
      where c st = do sw1 <- svToSV st a
                      sw2 <- svToSV st b
                      cmap <- readIORef (rconstMap st)
                      let cv1  = [cv | ((_, cv), sv) <- M.toList cmap, sv == sv1]
                          cv2  = [cv | ((_, cv), sv) <- M.toList cmap, sv == sv2]
                      case (cv1, cv2) of
                        ([x], [y]) | okCV x y -> newConst st $ opCV x y
                        _                     -> opS st k sv1 sv2

(with obvious modifications to call sites to get the proper arguments.)

But this means that we have to grab the constant list for every symbolically lifted operation, also do the
same for other places, etc.; for the rare opportunity of catching a @x .== x@ optimization. Even then, the
constants for the branches would still be generated. (i.e., in the above example we would still generate
@s1@ and @s2@, but would skip @s3@.)

It seems to me that the price to pay is rather high, as this is hardly the most common case; so we're opting
here to ignore these cases.

See http://github.com/LeventErkok/sbv/issues/379 for some further discussion.
-}
liftSV2 :: (State -> Kind -> SV -> SV -> IO SV) -> Kind -> SVal -> SVal -> Cached SV
liftSV2 opS k a b = cache c
  where c st = do sw1 <- svToSV st a
                  sw2 <- svToSV st b
                  opS st k sw1 sw2

liftSym2 :: (State -> Kind -> SV -> SV -> IO SV)
         -> [CV       -> CV      -> Bool]
         -> (AlgReal  -> AlgReal -> AlgReal)
         -> (Integer  -> Integer -> Integer)
         -> (Float    -> Float   -> Float)
         -> (Double   -> Double  -> Double)
         -> (FP       -> FP      -> FP)
         -> (Rational -> Rational-> Rational)
         -> SVal      -> SVal    -> SVal
liftSym2 _   okCV opCR opCI opCF opCD opFP opRA (SVal k (Left a)) (SVal _ (Left b)) | and [f a b | f <- okCV] = SVal k . Left  $! mapCV2 opCR opCI opCF opCD opFP opRA a b
liftSym2 opS _    _    _    _    _    _  _      a@(SVal k _)      b                                           = SVal k $ Right $  liftSV2 opS k a b

-- | Lift a unary floating-point operation that can work over 'Float',
-- 'Double', and t'FP' values.
liftFPSym1 :: String
           -> (State -> Kind -> SV -> IO SV)
           -> (Float -> Float)
           -> (Double -> Double)
           -> (FP -> FP)
           -> SVal -> SVal
liftFPSym1 o _ opCF opCD opFP (SVal k (Left a))
  = SVal k . Left  $! mapCV (noRealUnary o) (noIntUnary o) opCF opCD opFP (noRatUnary o) a
liftFPSym1 _ opS _ _ _ a@(SVal k _) = SVal k $ Right $ cache c
   where c st = do sva <- svToSV st a
                   opS st k sva

-- | Like 'liftFPSym1', but with an explicit rounding mode. Note that the native
-- Haskell operations on 'Float's or 'Double's are only used when the
-- 'RoundNearestTiesToEven' rounding mode is used (see the Haddocks for
-- 'floatDoubleRneCheck'). Otherwise, we compute via t'FP' values.
liftFPSymRM1 :: String
             -> (State -> Kind -> SV -> SV -> IO SV)
             -> (Float -> Float)
             -> (Double -> Double)
             -> (RoundingMode -> FP -> FP)
             -> SVal -> SVal -> SVal
liftFPSymRM1 o _ opCF opCD opFP rm (SVal k (Left a))
  | Just rm' <- svAsRoundingMode rm
  = SVal k . Left $! if floatDoubleRneCheck rm' a
                     then mapCV (noRealUnary o) (noIntUnary o) opCF opCD (opFP rm') (noRatUnary o) a
                     else viaFP k (opFP rm' (cvToFP a))
liftFPSymRM1 _ opS _ _ _ rm a@(SVal k _) = SVal k $ Right $ cache c
   where c st = do svrm <- svToSV st rm
                   sva <- svToSV st a
                   opS st k svrm sva

-- | Lift a binary floating-point operation that can work over 'Float',
-- 'Double', and t'FP' values.
liftFPSym2 :: String
           -> FPOp
           -> [CV -> CV -> Bool]
           -> (Float -> Float -> Float)
           -> (Double -> Double -> Double)
           -> (FP -> FP -> FP)
           -> SVal -> SVal -> SVal
liftFPSym2 o op checks opCF opCD opFP
  = liftSym2 (mkSymOp (IEEEFP op)) checks (noReal o) (noInt o) opCF opCD opFP (noRat o)

-- | Like 'liftFPSym2', but with an explicit rounding mode. Note that the native
-- Haskell operations on 'Float's or 'Double's are only used when the
-- 'RoundNearestTiesToEven' rounding mode is used (see the Haddocks for
-- 'floatDoubleRneCheck'). Otherwise, we compute via t'FP' values.
liftFPSymRM2 :: String
             -> (State -> Kind -> SV -> SV -> SV -> IO SV)
             -> (Float -> Float -> Float)
             -> (Double -> Double -> Double)
             -> (RoundingMode -> FP -> FP -> FP)
             -> SVal -> SVal -> SVal -> SVal
liftFPSymRM2 o _ opCF opCD opFP rm (SVal k (Left a)) (SVal _ (Left b))
  | Just rm' <- svAsRoundingMode rm
  = SVal k . Left $! if floatDoubleRneCheck rm' a
                     then mapCV2 (noReal o) (noInt o) opCF opCD (opFP rm') (noRat o) a b
                     else viaFP k (opFP rm' (cvToFP a) (cvToFP b))
liftFPSymRM2 _ opS _ _ _ rm a@(SVal k _) b = SVal k $ Right $ cache c
   where c st = do svrm <- svToSV st rm
                   sva <- svToSV st a
                   svb <- svToSV st b
                   opS st k svrm sva svb

-- | Lift a unary floating-point predicate that can work over 'Float',
-- 'Double', and t'FP' values.
liftFPPred :: (State -> Kind -> SV -> IO SV)
           -> (Float -> Bool)
           -> (Double -> Bool)
           -> (FP -> Bool)
           -> SVal -> SVal
liftFPPred _ opCF opCD opFP (SVal k (Left a)) =
  case cvVal a of
    CFloat f -> svBool $ opCF f
    CDouble d -> svBool $ opCD d
    CFP fp -> svBool $ opFP fp

    CAlgReal {} -> unexpected
    CInteger {} -> unexpected
    CRational {} -> unexpected
    CChar {} -> unexpected
    CString {} -> unexpected
    CList {} -> unexpected
    CSet {} -> unexpected
    CADT {} -> unexpected
    CTuple {} -> unexpected
    CArray {} -> unexpected
  where unexpected = error $ "Data.SBV.liftFPPred: Unexpected kind: " ++ show k
liftFPPred opS _ _ _ a = SVal KBool $ Right $ cache c
   where c st = do sva <- svToSV st a
                   opS st KBool sva

-- | Create a symbolic two argument operation; with shortcut optimizations
mkSymOpSC :: (SV -> SV -> Maybe SV) -> Op -> State -> Kind -> SV -> SV -> IO SV
mkSymOpSC shortCut op st k a b = maybe (newExpr st k (SBVApp op [a, b])) pure (shortCut a b)

-- | Create a symbolic two argument operation; no shortcut optimizations
mkSymOp :: Op -> State -> Kind -> SV -> SV -> IO SV
mkSymOp = mkSymOpSC (const (const Nothing))

mkSymOp1SC :: (SV -> Maybe SV) -> Op -> State -> Kind -> SV -> IO SV
mkSymOp1SC shortCut op st k a = maybe (newExpr st k (SBVApp op [a])) pure (shortCut a)

mkSymOp1 :: Op -> State -> Kind -> SV -> IO SV
mkSymOp1 = mkSymOp1SC (const Nothing)

mkSymOp3 :: Op -> State -> Kind -> SV -> SV -> SV -> IO SV
mkSymOp3 op st k a b c = newExpr st k (SBVApp op [a, b, c])

-- | Predicate for optimizing word operations like (+) and (*).
-- NB. We specifically do *not* match for Double/Float; because
-- FP-arithmetic doesn't obey traditional rules. For instance,
-- 0 * x = 0 fails if x happens to be NaN or +/- Infinity. So,
-- we merely return False when given a floating-point value here.
isConcreteZero :: SVal -> Bool
isConcreteZero (SVal _     (Left (CV _     (CInteger n)))) = n == 0
isConcreteZero (SVal KReal (Left (CV KReal (CAlgReal v)))) = isExactRational v && v == 0
isConcreteZero _                                           = False

-- | Predicate for optimizing word operations like (+) and (*).
-- NB. See comment on 'isConcreteZero' for why we don't match
-- for Float/Double values here.
isConcreteOne :: SVal -> Bool
isConcreteOne (SVal _     (Left (CV _     (CInteger 1)))) = True
isConcreteOne (SVal KReal (Left (CV KReal (CAlgReal v)))) = isExactRational v && v == 1
isConcreteOne _                                           = False

-- | Predicate for optimizing bitwise operations. The unbounded integer case of checking
-- against -1 might look dubious, but that's how Haskell treats 'Integer' as a member
-- of the Bits class, try @(-1 :: Integer) `testBit` i@ for any @i@ and you'll get 'True'.
isConcreteOnes :: SVal -> Bool
isConcreteOnes (SVal _ (Left (CV (KBounded b w) (CInteger n)))) = n == if b then -1 else bit w - 1
isConcreteOnes (SVal _ (Left (CV KUnbounded     (CInteger n)))) = n == -1  -- see comment above
isConcreteOnes (SVal _ (Left (CV KBool          (CInteger n)))) = n == 1
isConcreteOnes _                                                = False

-- | Predicate for optimizing comparisons.
isConcreteMax :: SVal -> Bool
isConcreteMax (SVal _ (Left (CV (KBounded False w) (CInteger n)))) = n == bit w - 1
isConcreteMax (SVal _ (Left (CV (KBounded True  w) (CInteger n)))) = n == bit (w - 1) - 1
isConcreteMax (SVal _ (Left (CV KBool              (CInteger n)))) = n == 1
isConcreteMax _                                                    = False

-- | Predicate for optimizing comparisons.
isConcreteMin :: SVal -> Bool
isConcreteMin (SVal _ (Left (CV (KBounded False _) (CInteger n)))) = n == 0
isConcreteMin (SVal _ (Left (CV (KBounded True  w) (CInteger n)))) = n == - bit (w - 1)
isConcreteMin (SVal _ (Left (CV KBool              (CInteger n)))) = n == 0
isConcreteMin _                                                    = False

-- | Fold arithmetic on real literals only when they are exact rationals.
-- Other kinds pass this check unconditionally.
isExactRationalIfReal :: CV -> Bool
isExactRationalIfReal (CV _ (CAlgReal x)) = isExactRational x
isExactRationalIfReal _                   = True

-- | Check both operands of a binary operation.
rationalCheck :: CV -> CV -> Bool
rationalCheck a b = isExactRationalIfReal a && isExactRationalIfReal b

-- | Leave division and remainder by zero symbolic for unbounded integers.
nonzeroCheck :: CV -> CV -> Bool
nonzeroCheck _ b = cvVal b /= CInteger 0

-- | Same as rationalCheck, except for SBV's
rationalSBVCheck :: SVal -> SVal -> Bool
rationalSBVCheck (SVal KReal (Left a)) (SVal KReal (Left b)) = rationalCheck a b
rationalSBVCheck _                     _                     = True

-- | Predicate to check if a concrete 'Float' or 'Double' value uses the
-- 'RoundNearestTiesToEven' rounding mode. This is necessary because the native
-- Haskell operations on 'Float's and 'Double's assume this rounding mode, so
-- for other rounding modes we concretely evaluate via t'FP' values instead.
--
-- Note that this check skips concrete t'FP' values, which support concrete
-- evaluation with any rounding mode.
floatDoubleRneCheck :: RoundingMode -> CV -> Bool
floatDoubleRneCheck rm cv =
  case cvKind cv of
    KFloat -> rmIsRne
    KDouble -> rmIsRne
    _ -> True
  where
    rmIsRne | RoundNearestTiesToEven <- rm = True
            | True                         = False

noInt :: String -> Integer -> Integer -> a
noInt o a b = error $ "SBV.Integer." ++ o ++ ": Unexpected arguments: " ++ show (a, b)

noReal :: String -> AlgReal -> AlgReal -> a
noReal o a b = error $ "SBV.AlgReal." ++ o ++ ": Unexpected arguments: " ++ show (a, b)

noFloat :: String -> Float -> Float -> a
noFloat o a b = error $ "SBV.Float." ++ o ++ ": Unexpected arguments: " ++ show (a, b)

noDouble :: String -> Double -> Double -> a
noDouble o a b = error $ "SBV.Double." ++ o ++ ": Unexpected arguments: " ++ show (a, b)

noFP :: String -> FP -> FP -> a
noFP o a b = error $ "SBV.FPR." ++ o ++ ": Unexpected arguments: " ++ show (a, b)

noRat:: String -> Rational -> Rational -> a
noRat o a b = error $ "SBV.Rational." ++ o ++ ": Unexpected arguments: " ++ show (a, b)

noIntUnary :: String -> Integer -> a
noIntUnary o a = error $ "SBV.Integer." ++ o ++ ": Unexpected argument: " ++ show a

noRealUnary :: String -> AlgReal -> a
noRealUnary o a = error $ "SBV.AlgReal." ++ o ++ ": Unexpected argument: " ++ show a

noFloatUnary :: String -> Float -> a
noFloatUnary o a = error $ "SBV.Float." ++ o ++ ": Unexpected argument: " ++ show a

noDoubleUnary :: String -> Double -> a
noDoubleUnary o a = error $ "SBV.Double." ++ o ++ ": Unexpected argument: " ++ show a

noFPUnary :: String -> FP -> a
noFPUnary o a = error $ "SBV.FPR." ++ o ++ ": Unexpected argument: " ++ show a

noRatUnary :: String -> Rational -> a
noRatUnary o a = error $ "SBV.Rational." ++ o ++ ": Unexpected argument: " ++ show a

-- | 'svLessThan' handles structural comparisons directly.
svStructuralLessThan :: SVal -> SVal -> SVal
svStructuralLessThan = svLessThan

-- | Test whether compare would give LT, continuing with rest on EQ.
-- In particular, compare NaN y gives GT, even if y is another NaN.
svLexLess :: SVal -> SVal -> SVal -> SVal
svLexLess x y rest
  | KTuple ks <- kindOf x = walk (tupleFields ks x) (tupleFields ks y)
  | KList k   <- kindOf x = walk (elements k x) (elements k y)
  | KADT{}    <- kindOf x = adtLT x y (Just rest)
  | True                  = svLessThan x y `svOr` (svEqual x y `svAnd` rest)
  where walk []     []     = rest
        walk []     (_:_)  = svTrue
        walk (_:_)  []     = svFalse
        walk (a:as) (b:bs) = svLexLess a b (walk as bs)

        elements k (SVal _ (Left (CV _ (CList vs)))) = [SVal k (Left (CV k v)) | v <- vs]
        elements _ t                                 = unsupportedListOrder (kindOf t)

-- | A final tuple field uses (<), whereas an earlier field uses compare
-- and continues on EQ. Pass that distinction down through Maybe and Either.
-- Check the Haskell origin since users can declare unrelated types with
-- the same name. Other ADTs have no ordering we can infer from their fields.
adtLT :: SVal -> SVal -> Maybe SVal -> SVal
adtLT x y rest
  | KADT _ [(_, a)] _ <- k, adtOrigin k == Just (qualifiedADTName ''Maybe)
  = svIte (adtTest "Just" x) (svIte (adtTest "Just" y) (payload "Just" a) svFalse)
                             (svIte (adtTest "Just" y) svTrue equal)
  | KADT _ [(_, a), (_, b)] _ <- k, adtOrigin k == Just (qualifiedADTName ''Either)
  = svIte (adtTest "Left" x) (svIte (adtTest "Left" y) (payload "Left" a) svTrue)
                             (svIte (adtTest "Left" y) svFalse (payload "Right" b))
  | KADT _ _ cs@(_:_) <- k, all (null . snd) cs
  = enumLT (map fst cs)
  | True
  = unsupportedOrder k
  where k     = kindOf x
        equal = fromMaybe svFalse rest

        -- Enumeration order is declaration order. The last remaining
        -- constructor needs no test, since both arguments must have it.
        enumLT (c:cs@(_:_)) = svIte (matches x) (svIte (matches y) equal svTrue)
                                               (svIte (matches y) svFalse (enumLT cs))
          where matches v = svEqual v (SVal k (Left (CV k (CADT (c, [])))))
        enumLT [_] = equal
        enumLT []  = unsupportedOrder k

        payload c a = case rest of
                        Nothing -> svLessThan (field c a x) (field c a y)
                        Just r  -> svLexLess  (field c a x) (field c a y) r

        field c = adtField c 1

-- | Compare matching constructors of a nonrecursive ADT. A selector is
-- evaluated only after both operands pass the constructor test.
adtEq :: (Kind -> Kind) -> [(String, [Kind])] -> SVal -> SVal -> SVal
adtEq instantiate cs x y = foldr (svOr . match) svFalse cs
  where match (c, ks) = svIte (adtTest c x `svAnd` adtTest c y)
                              (foldr svAnd svTrue (zipWith (same c) [1..] ks)) svFalse
        same c i k    = let field = adtField c i (instantiate k)
                        in svEqual (field x) (field y)

adtTest :: String -> SVal -> SVal
adtTest c (SVal _ (Left (CV _ (CADT (d, _))))) = svBool (c == d)
adtTest c v = adtApply KBool (ADTTester (T.pack ("is-" ++ c)) KBool) v

adtField :: String -> Int -> Kind -> SVal -> SVal
adtField _ i k (SVal _ (Left (CV _ (CADT (_, fs))))) = SVal k (Left (CV k (snd (fs !! (i - 1)))))
adtField c i k v = adtApply k (ADTAccessor (T.pack ("get" ++ c ++ "_" ++ show i)) k Nothing) v

adtApply :: Kind -> ADTOp -> SVal -> SVal
adtApply k op v = SVal k $ Right $ cache $ \st -> svToSV st v >>= mkSymOp1 (ADTOp op) st k

unsupportedOrder :: Kind -> a
unsupportedOrder k = error $ "Data.SBV.OrdSymbolic: Cannot order values of type " ++ show k

unsupportedListOrder :: Kind -> a
unsupportedListOrder k = error $ "Data.SBV.OrdSymbolic: Cannot order symbolic lists of type " ++ show k

-- | Lexicographic ordering for both literal and symbolic tuples.
tupleLT :: [Kind] -> SVal -> SVal -> SVal
tupleLT ks x y = walk $ zip (tupleFields ks x) (tupleFields ks y)
  where walk []            = svFalse
        walk [(a, b)]      = a `svLessThan` b
        walk ((a, b):rest) = svLexLess a b (walk rest)

-- | Ordinary equality compares fields, so opposite zeros are equal and NaNs are unequal.
tupleEq :: [Kind] -> SVal -> SVal -> SVal
tupleEq ks x y = foldr svAnd svTrue $ zipWith svEqual (tupleFields ks x) (tupleFields ks y)

tupleFields :: [Kind] -> SVal -> [SVal]
tupleFields ks (SVal _ (Left (CV _ (CTuple vs)))) = zipWith (\k v -> SVal k (Left (CV k v))) ks vs
tupleFields ks t                                  = zipWith field [1..] ks
  where field i k = SVal k $ Right $ cache $ \st -> do
                      sv <- svToSV st t
                      newExpr st k $ SBVApp (TupleAccess i (length ks)) [sv]

-- | Convert an 'Data.SBV.SWord32' to an 'Data.SBV.SFloat', preserving the
-- bit-correspondence. Note that since the representation for @NaN@s are not
-- unique, there are multiple word values for which this function will return a
-- single, distinguished @NaN@ value.
svSWord32AsFloat :: SVal -> SVal
svSWord32AsFloat w@(SVal kindFrom x)
  | KBounded _ 32 <- kindFrom
  = case x of
      Left (CV _ (CInteger w'))
        -> SVal kindTo $ Left $ CV kindTo $ CFloat $ wordToFloat $ fromInteger w'
      _ -> SVal kindTo $ Right $ cache y
  | True
  = error $ "svSWord32AsFloat: not a 32-bit word type: " ++ show kindFrom
  where kindTo = KFloat
        y st = do svw <- svToSV st w
                  mkSymOp1 (IEEEFP (FP_Reinterpret kindFrom kindTo)) st kindTo svw

-- | Convert an 'Data.SBV.SWord64' to an 'Data.SBV.SDouble', preserving the
-- bit-correspondence. Note that since the representation for @NaN@s are not
-- unique, there are multiple word values for which this function will return a
-- single, distinguished @NaN@ value.
svSWord64AsDouble :: SVal -> SVal
svSWord64AsDouble w@(SVal kindFrom x)
  | KBounded _ 64 <- kindFrom
  = case x of
      Left (CV _ (CInteger w'))
        -> SVal kindTo $ Left $ CV kindTo $ CDouble $ wordToDouble $ fromInteger w'
      _ -> SVal kindTo $ Right $ cache y
  | True
  = error $ "svSWord64AsDouble: not a 64-bit word type: " ++ show kindFrom
  where kindTo = KDouble
        y st = do svw <- svToSV st w
                  mkSymOp1 (IEEEFP (FP_Reinterpret kindFrom kindTo)) st kindTo svw

-- | Convert a word to a float (using the given exponent and significand sizes)
-- containing the word's corresponding bit pattern. Note that since the
-- representation for @NaN@s are not unique, there are multiple word values for
-- which this function will return a single, distinguished @NaN@ value.
svSWordAsFloatingPoint :: Int -- ^ Exponent size
                       -> Int -- ^ Significand size
                       -> SVal -> SVal
svSWordAsFloatingPoint eb sb w@(SVal kindFrom x)
  | KBounded _ _ <- kindFrom
  = case x of
      Left (CV _ (CInteger w'))
        -> SVal kindTo $ Left $ CV kindTo $ CFP $ fpFromBits eb sb $ fromInteger w'
      _ -> SVal kindTo $ Right $ cache y
  | True
  = error $ "svSWordAsFloatingPoint: non-word type: " ++ show kindFrom
  where kindTo = KFP eb sb
        y st = do svw <- svToSV st w
                  mkSymOp1 (IEEEFP (FP_Reinterpret kindFrom kindTo)) st kindTo svw

-- | Convert an 'Data.SBV.SFloat' to an 'Data.SBV.SWord32', preserving the bit-correspondence. Note that since the
-- representation for @NaN@s are not unique, this function will return a symbolic value when given a
-- concrete @NaN@.
--
-- Implementation note: Since there's no corresponding function in SMTLib for conversion to
-- bit-representation due to partiality, we use a translation trick by allocating a new word variable,
-- converting it to float, and requiring it to be equivalent to the input. In code-generation mode, we simply map
-- it to a simple conversion.
svFloatAsSWord32 :: SVal -> SVal
svFloatAsSWord32 (SVal KFloat (Left (CV KFloat (CFloat f))))
   | not (isNaN f)
   = let w32 = KBounded False 32
     in SVal w32 $ Left $ CV w32 $ CInteger (fromIntegral (floatToWord f))
svFloatAsSWord32 fVal@(SVal KFloat _)
  = SVal w32 (Right (cache y))
  where w32  = KBounded False 32
        y st = do cg <- isCodeGenMode st
                  if cg
                     then do f <- svToSV st fVal
                             newExpr st w32 (SBVApp (IEEEFP (FP_Reinterpret KFloat w32)) [f])
                     else do n   <- newInternalVariable st w32
                             ysw <- newExpr st KFloat (SBVApp (IEEEFP (FP_Reinterpret w32 KFloat)) [n])
                             definingConstraint st $ fVal `svStrongEqual` SVal KFloat (Right (cache (\_ -> pure ysw)))
                             pure n
svFloatAsSWord32 (SVal k _) = error $ "svFloatAsSWord32: non-float type: " ++ show k

-- | Convert an 'Data.SBV.SDouble' to an 'Data.SBV.SWord64', preserving the bit-correspondence. Note that since the
-- representation for @NaN@s are not unique, this function will return a symbolic value when given a
-- concrete @NaN@.
--
-- Implementation note: Since there's no corresponding function in SMTLib for conversion to
-- bit-representation due to partiality, we use a translation trick by allocating a new word variable,
-- converting it to float, and requiring it to be equivalent to the input. In code-generation mode, we simply map
-- it to a simple conversion.
svDoubleAsSWord64 :: SVal -> SVal
svDoubleAsSWord64 (SVal KDouble (Left (CV KDouble (CDouble f))))
   | not (isNaN f)
   = let w64 = KBounded False 64
     in SVal w64 $ Left $ CV w64 $ CInteger (fromIntegral (doubleToWord f))
svDoubleAsSWord64 fVal@(SVal KDouble _)
  = SVal w64 (Right (cache y))
  where w64  = KBounded False 64
        y st = do cg <- isCodeGenMode st
                  if cg
                     then do f <- svToSV st fVal
                             newExpr st w64 (SBVApp (IEEEFP (FP_Reinterpret KDouble w64)) [f])
                     else do n   <- newInternalVariable st w64
                             ysw <- newExpr st KDouble (SBVApp (IEEEFP (FP_Reinterpret w64 KDouble)) [n])
                             definingConstraint st $ fVal `svStrongEqual` SVal KDouble (Right (cache (\_ -> pure ysw)))
                             pure n
svDoubleAsSWord64 (SVal k _) = error $ "svDoubleAsSWord64: non-float type: " ++ show k

-- | Convert a float to the word containing the corresponding bit pattern
svFloatingPointAsSWord :: SVal -> SVal
svFloatingPointAsSWord (SVal (KFP eb sb) (Left (CV _ (CFP f@(FP _ _ fpV)))))
  | not (isNaN f)
  = let wN = KBounded False (eb + sb)
    in SVal wN $ Left $ CV wN $ CInteger $ bfToBits (mkBFOpts eb sb NearEven) fpV
svFloatingPointAsSWord fVal@(SVal kFrom@(KFP eb sb) _)
  = SVal kTo (Right (cache y))
  where kTo   = KBounded False (eb + sb)
        y st = do cg <- isCodeGenMode st
                  if cg
                     then do f <- svToSV st fVal
                             newExpr st kTo (SBVApp (IEEEFP (FP_Reinterpret kFrom kTo)) [f])
                     else do n   <- newInternalVariable st kTo
                             ysw <- newExpr st kFrom (SBVApp (IEEEFP (FP_Reinterpret kTo kFrom)) [n])
                             definingConstraint st $ fVal `svStrongEqual` SVal kFrom (Right (cache (\_ -> pure ysw)))
                             pure n
svFloatingPointAsSWord (SVal k _) = error $ "svFloatingPointAsSWord: non-float type: " ++ show k

{- HLint ignore svIte     "Eta reduce"         -}
{- HLint ignore svLazyIte "Eta reduce"         -}
{- HLint ignore module    "Reduce duplication" -}
