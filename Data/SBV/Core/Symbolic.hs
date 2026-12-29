-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Core.Symbolic
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Symbolic values
-----------------------------------------------------------------------------

{-# LANGUAGE BangPatterns               #-}
{-# LANGUAGE DefaultSignatures          #-}
{-# LANGUAGE DeriveAnyClass             #-}
{-# LANGUAGE DeriveDataTypeable         #-}
{-# LANGUAGE DeriveFunctor              #-}
{-# LANGUAGE DeriveGeneric              #-}
{-# LANGUAGE DerivingStrategies         #-}
{-# LANGUAGE FlexibleInstances          #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE LambdaCase                 #-}
{-# LANGUAGE MultiParamTypeClasses      #-}
{-# LANGUAGE NamedFieldPuns             #-}
{-# LANGUAGE OverloadedStrings          #-}
{-# LANGUAGE PatternSynonyms            #-}
{-# LANGUAGE RankNTypes                 #-}
{-# LANGUAGE ScopedTypeVariables        #-}
{-# LANGUAGE StandaloneDeriving         #-}
{-# LANGUAGE TypeOperators              #-}
{-# LANGUAGE UndecidableInstances       #-}
{-# LANGUAGE ViewPatterns               #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-orphans #-}

module Data.SBV.Core.Symbolic
  ( NodeId(..)
  , SV(..), swKind, trueSV, falseSV
  , Op(..), PBOp(..), OvOp(..), FPOp(..), NROp(..), StrOp(..), RegExOp(..), SeqOp(..), SetOp(..), SpecialRelOp(..), ADTOp(..)
  , RegExp(..), regExpToSMTString, validateRegExp
  , SMTLambda(SMTLambda), smtLambdaWithInfo, smtLambdaText, smtLambdaInfo
  , Quantifier(..), needsExistentials, SBVContext(..), globalSBVContext, VarContext(..)
  , SBVType(..), svUninterpreted, svUninterpretedNamedArgs, newUninterpreted
  , SVal(..)
  , svMkSymVar, sWordN, sWordN_, sIntN, sIntN_
  , svToSV, svToSymSV, forceSVArg, variableContext, SVCache(..), checkedBranches
  , SBVExpr(..), newExpr, isCodeGenMode, isSafetyCheckingIStage, isRunIStage, isSetupIStage
  , Cached, cache, uncache, lookupCachedSV, modifyState, modifyIncState
  , NamedSymVar(..), Name, UserInputs, Inputs(..), getSV, swNodeId
  , getUserName', getUserName
  , lookupInput , getSValPathCondition, extendSValPathCondition
  , getTableIndex
  , SBVPgm(..), MonadSymbolic(..), SymbolicT, Symbolic, runSymbolic, mkNewState, runSymbolicInState, State(..), SMTDef(SMTDef), smtDefWithInfo, smtDefInfo, smtDefEq, conflictError, NameRole(..), claimName, IncMode(..), withNewIncState, IncState(..), incrementInternalCounter, incrementFreshNameCounter
  , inSMTMode, SBVRunMode(..), IStage(..), Result(..), ResultInp(..), UICodeKind(..), UIName(..)
  , registerKind, registerLabel, recordObservable
  , addAssertion, addNewSMTOption, imposeConstraint, internalConstraint, definingConstraint, newInternalVariable, lambdaVar, quantVar
  , SMTLibPgm(..), SMTLibVersion(..), smtLibVersionExtension, smtLibPgmText
  , SolverCapabilities(..)
  , extractSymbolicSimulationState, CnstMap
  , OptimizeStyle(..), Objective(..), Penalty(..), objectiveName, addSValOptGoal
  , MonadQuery(..), QueryT(..), Query, QueryState(..), QueryContext(..), ModelState(..)
  , SMTScript(..), Solver(..), SMTSolver(..), SMTResult(..), SMTModel(..), SMTConfig(..), TPOptions(..), SMTEngine
  , validationRequested, outputSVal, ProgInfo(..), mustIgnoreVar, getRootState, checkMeasureContext, Unchecked(..), uncheckedFunctions
  , LambdaInfo(..), CompileFrame(..), showNROp
  ) where

import Control.DeepSeq             (NFData(..))
import Control.Monad               (foldM, void, when, unless)
import Control.Monad.Except        (MonadError, ExceptT)
import Control.Monad.Reader        (MonadReader(..), ReaderT, runReaderT,
                                    mapReaderT)
import Control.Monad.State.Lazy    (MonadState)
import Control.Monad.Trans         (MonadIO(liftIO), MonadTrans(lift))
import Control.Monad.Trans.Maybe   (MaybeT)
import Control.Monad.Writer.Strict (MonadWriter)
import Data.Dynamic                (Dynamic)
import Data.IORef                  (IORef, newIORef, readIORef, writeIORef)
import Data.List                   (intercalate)
import Data.Maybe                  (fromMaybe, isJust)
import Data.String                 (IsString(fromString))

import Data.Time (getCurrentTime, UTCTime)

import Data.Int (Int64)

import GHC.Stack
import GHC.Stack.Types
import GHC.Generics (Generic)

import qualified Control.Exception as C
import qualified Control.Monad.State.Lazy    as LS
import qualified Control.Monad.State.Strict  as SS
import qualified Control.Monad.Writer.Lazy   as LW
import qualified Control.Monad.Writer.Strict as SW
import qualified Data.IORef                  as R    (modifyIORef')
import qualified Data.Generics               as G    (Data(..))
import qualified Data.Generics.Uniplate.Data as G
import qualified Data.IntMap.Strict          as IMap (IntMap, empty, lookup, insert, insertWith, maxViewWithKey)
import qualified Data.IntSet                 as ISet (IntSet, empty, insert, null, union, intersection, difference, toList)
import qualified Data.Map.Strict             as Map  (Map, empty, toList, lookup, insert, size, keysSet, member, null, keys, elems, union)
import qualified Data.Set                    as Set  (Set, empty, toList, toAscList, insert, member, notMember, null, fromList)
import qualified Data.Foldable               as F    (toList)
import qualified Data.Sequence               as S    (Seq, empty, (|>), lookup, elemIndexL, length, index)
import qualified Data.Text                   as T
import           Data.Text                   (Text)

import System.Directory (canonicalizePath)
import System.FilePath (equalFilePath)
import System.Mem.StableName
import System.Random

import Data.SBV.Core.Kind
import Data.SBV.Core.Concrete
import Data.SBV.SMT.SMTLibNames
import Data.SBV.Utils.TDiff   (Timing)
import Data.SBV.Utils.Lib     (stringToQFS, barify, mapToSortedList, showText)
import Data.SBV.Utils.Numeric (RoundingMode)

import Data.Containers.ListUtils (nubOrd)

import Data.SBV.Control.Types


-- | Context identifier. 0 is reserved global context
newtype SBVContext = SBVContext Int64 deriving (Eq, Ord, G.Data, Show)

instance NFData SBVContext where
  rnf (SBVContext i) = i `seq` ()

-- | Global context
globalSBVContext :: SBVContext
globalSBVContext = SBVContext 0

-- | Generate context. We make sure it isn't 0, i.e., the global context
-- The "hope" here is that each time we call this we get a different context number.
-- A random number doesn't necessarily have to do that, but I think the pseudo-generator
-- has a large enough period for this to go through OK.
genSBVContext :: IO SBVContext
genSBVContext = do ctx <- SBVContext <$> randomIO
                   if ctx == globalSBVContext   -- unlikely, but possible
                      then genSBVContext
                      else pure ctx

-- | A symbolic node id
newtype NodeId = NodeId { getId :: (SBVContext, Maybe Int, Int) } -- Lambda-level, and node-id
  deriving (Ord, G.Data)

-- Equality is pair-wise, except we accommodate for negative node-id; which is reserved for true/false
instance Eq NodeId where
  NodeId n1@(_, _, i) == NodeId n2@(_, _, j)
     | i < 0 && j < 0
     = i == j
     | True
     = n1 == n2

-- | A symbolic word, tracking its kind and node representing it
data SV = SV !Kind !NodeId
        deriving G.Data

-- | For equality, we merely use the lambda-level/node-id
instance Eq SV where
  SV _ n1 == SV _ n2 = n1 == n2

-- | Again, simply use the lambda-level/node-id for ordering
instance Ord SV where
  SV _ n1 `compare` SV _ n2 = n1 `compare` n2

instance HasKind SV where
  kindOf (SV k _) = k

instance Show SV where
  show (SV _ (NodeId (_, l, n))) = case n of
                                     -2 -> "false"
                                     -1 -> "true"
                                     _  -> prefix ++ 's' : show n
        where prefix = case l of
                         Nothing -> "arg"   -- top-level lambda
                         Just 0  -> ""
                         Just i  -> 'l' : show i ++ "_"

-- | Kind of a symbolic word.
swKind :: SV -> Kind
swKind (SV k _) = k

-- | retrieve the node id of a symbolic word
swNodeId :: SV -> NodeId
swNodeId (SV _ nid) = nid

-- | Forcing an argument; this is a necessary evil to make sure all the arguments
-- to an uninterpreted function are evaluated before called; the semantics of uninterpreted
-- functions is necessarily strict; deviating from Haskell's
forceSVArg :: SV -> IO ()
forceSVArg (SV k n) = k `seq` n `seq` pure ()

-- | Constant False as an t'SV'. Note that this value always occupies slot -2 and level 0.
falseSV :: SV
falseSV = SV KBool $ NodeId (globalSBVContext, Just 0, -2)

-- | Constant True as an t'SV'. Note that this value always occupies slot -1 and level 0.
trueSV :: SV
trueSV  = SV KBool $ NodeId (globalSBVContext, Just 0, -1)

-- | Symbolic operations
data Op = Plus
        | Times
        | Minus
        | UNeg
        | Abs
        | Quot
        | Rem
        | Equal Bool   -- ^ If bool is True then this is strong (i.e., object equality). Matters for floats or structures containing them.
        | Implies
        | NotEqual
        | LessThan
        | GreaterThan
        | LessEq
        | GreaterEq
        | Ite
        | And
        | Or
        | XOr
        | Not
        | Shl
        | Shr
        | Rol Int
        | Ror Int
        | Divides Integer                       -- divides k n is True if k divides n. k must be > 0 constant
        | Extract Int Int                       -- Extract i j: extract bits i to j. Least significant bit is 0 (big-endian)
        | Join                                  -- Concat two words to form a bigger one, in the order given
        | ZeroExtend Int
        | SignExtend Int
        | LkUp (Int, Kind, Kind, Int) !SV !SV   -- (table-index, arg-type, res-type, length of the table) index out-of-bounds-value
        | KindCast Kind Kind
        | Uninterpreted T.Text
        | CError T.Text String                  -- C only. Keep the free symbol for rendering lambda bodies.
        | QuantifiedBool T.Text                 -- When we generate a forall/exists (nested etc.) boolean value. NB. This used to be "QuantifiedBool [Op] String", keeping track of Ops. That turned out to cause memory leaks. So avoid that.
        | SpecialRelOp Kind SpecialRelOp        -- Generate the equality to the internal operation
        | Label String                          -- Essentially no-op; useful for code generation to emit comments.
        | IEEEFP FPOp                           -- Floating-point ops, categorized separately
        | NonLinear NROp                        -- Non-linear ops (mostly trigonometric), categorized separately
        | OverflowOp    OvOp                    -- Overflow-ops, categorized separately
        | PseudoBoolean PBOp                    -- Pseudo-boolean ops, categorized separately
        | RegExOp RegExOp                       -- RegEx operations, categorized separately
        | StrOp StrOp                           -- String ops, categorized separately
        | SeqOp SeqOp                           -- Sequence ops, categorized separately
        | SetOp SetOp                           -- Set operations, categorized separately
        | TupleConstructor Int                  -- Construct an n-tuple
        | TupleAccess Int Int                   -- Access element i of an n-tuple; second argument is n
        | RationalConstructor                   -- Construct a rational from a numerator and a non-zero denominator
        | ADTOp ADTOp                           -- ADT access/construction/testing

        -- Arrays
        | ArrayInit (Either (Kind, Kind) SMTLambda) -- An array value, created either from a lambda or a symbolic value. Kind is the
        | ReadArray                                 -- Reading an array value
        | WriteArray                                -- Writing to an array
        deriving (Eq, Ord, Generic, G.Data, NFData)

-- | ADT operations
data ADTOp = ADTConstructor T.Text Kind    -- Construct an ADT. Kind is the kind of the result.
           | ADTTester      T.Text Kind    -- Check if top-level constructor matches. Kind is the kind of the result.
           | ADTAccessor    T.Text Kind (Maybe (FilePath, Int)) -- Result kind and optional C diagnostic source location.
           deriving (Eq, Ord, Generic, G.Data, NFData)

-- | Special relations supported by z3
data SpecialRelOp = IsPartialOrder         String
                  | IsLinearOrder          String
                  | IsTreeOrder            String
                  | IsPiecewiseLinearOrder String
                  deriving (Eq, Ord, G.Data, Show)

instance NFData SpecialRelOp where
  rnf (IsPartialOrder         n) = rnf n
  rnf (IsLinearOrder          n) = rnf n
  rnf (IsTreeOrder            n) = rnf n
  rnf (IsPiecewiseLinearOrder n) = rnf n

-- | Floating point operations
data FPOp = FP_Cast        Kind Kind SV   -- From-Kind, To-Kind, RoundingMode. This is "value" conversion
          | FP_Reinterpret Kind Kind      -- From-Kind, To-Kind. This is bit-reinterpretation using IEEE-754 interchange format
          | FP_Abs
          | FP_Neg
          | FP_Add
          | FP_Sub
          | FP_Mul
          | FP_Div
          | FP_FMA
          | FP_Sqrt
          | FP_Rem
          | FP_RoundToIntegral
          | FP_Min
          | FP_Max
          | FP_ObjEqual
          | FP_IsNormal
          | FP_IsSubnormal
          | FP_IsZero
          | FP_IsInfinite
          | FP_IsNaN
          | FP_IsNegative
          | FP_IsPositive
          deriving (Eq, Ord, G.Data, NFData, Generic)

-- Note that the show instance maps to the SMTLib names. We need to make sure
-- this mapping stays correct through SMTLib changes. The only exception
-- is FP_Cast; where we handle different source/origins explicitly later on.
instance Show FPOp where
   show (FP_Cast f t r)      = "(FP_Cast: " ++ show f ++ " -> " ++ show t ++ ", using RM [" ++ show r ++ "])"
   show (FP_Reinterpret f t) = case t of
                                  KFloat    -> "(_ to_fp 8 24)"
                                  KDouble   -> "(_ to_fp 11 53)"
                                  KFP eb sb -> "(_ to_fp " ++ show eb ++ " " ++ show sb ++ ")"
                                  _         -> error $ "SBV.FP_Reinterpret: Unexpected conversion: " ++ show f ++ " to " ++ show t
   show FP_Abs               = "fp.abs"
   show FP_Neg               = "fp.neg"
   show FP_Add               = "fp.add"
   show FP_Sub               = "fp.sub"
   show FP_Mul               = "fp.mul"
   show FP_Div               = "fp.div"
   show FP_FMA               = "fp.fma"
   show FP_Sqrt              = "fp.sqrt"
   show FP_Rem               = "fp.rem"
   show FP_RoundToIntegral   = "fp.roundToIntegral"
   show FP_Min               = "fp.min"
   show FP_Max               = "fp.max"
   show FP_ObjEqual          = "="
   show FP_IsNormal          = "fp.isNormal"
   show FP_IsSubnormal       = "fp.isSubnormal"
   show FP_IsZero            = "fp.isZero"
   show FP_IsInfinite        = "fp.isInfinite"
   show FP_IsNaN             = "fp.isNaN"
   show FP_IsNegative        = "fp.isNegative"
   show FP_IsPositive        = "fp.isPositive"

-- | Non-linear operations. We do *not* on purpose deriving Show here, nor give a show instance,
-- since different solvers call these functions with different names.
data NROp = NR_Sin
          | NR_Cos
          | NR_Tan
          | NR_ASin
          | NR_ACos
          | NR_ATan
          | NR_Sqrt
          | NR_Sinh
          | NR_Cosh
          | NR_Tanh
          | NR_Exp
          | NR_Log
          | NR_Pow
          | NR_IntPow
          deriving (Eq, Ord, G.Data, NFData, Generic)

-- | Show a non-linear op. Unfortunately this can't be generically done since different
-- solvers use different names for some of these ops.
showNROp :: Solver -> NROp -> String
showNROp slvr = sh
  where sh NR_Sin    = "sin"
        sh NR_Cos    = "cos"
        sh NR_Tan    = "tan"
        sh NR_ASin   = arc ++ "sin"
        sh NR_ACos   = arc ++ "cos"
        sh NR_ATan   = arc ++ "tan"
        sh NR_Sinh   = "sinh"
        sh NR_Cosh   = "cosh"
        sh NR_Tanh   = "tanh"
        sh NR_Sqrt   = "sqrt"
        sh NR_Exp    = "exp"
        sh NR_Log    = "log"
        sh NR_Pow    = "pow"
        sh NR_IntPow = "**"   -- SMT-LIB Int-theory exponentiation

        -- DReal uses asin/acos etc. CVC5 uses arcsin. Other solvers probably
        -- don't even support these. But this isn't the right place to bail-out
        -- about it; so we just put "arc" following CVC5 here.
        arc = case slvr of
                DReal -> "a"
                _     -> "arc"

-- | Pseudo-boolean operations
data PBOp = PB_AtMost  Int        -- ^ At most k
          | PB_AtLeast Int        -- ^ At least k
          | PB_Exactly Int        -- ^ Exactly k
          | PB_Le      [Int] Int  -- ^ At most k,  with coefficients given. Generalizes PB_AtMost
          | PB_Ge      [Int] Int  -- ^ At least k, with coefficients given. Generalizes PB_AtLeast
          | PB_Eq      [Int] Int  -- ^ Exactly k,  with coefficients given. Generalized PB_Exactly
          deriving (Eq, Ord, Show, G.Data, NFData, Generic)

-- | Overflow operations
data OvOp = PlusOv Bool           -- ^ Addition    overflow.    Bool is True if signed.
          | SubOv  Bool           -- ^ Subtraction overflow.    Bool is True if signed.
          | MulOv  Bool           -- ^ Multiplication overflow. Bool is True if signed.
          | DivOv                 -- ^ Division overflow.       Only signed, since unsigned division does not overflow.
          | NegOv                 -- ^ Unary negation overflow. Only signed, since unsigned negation does not overflow.
          deriving (Eq, Ord, G.Data, NFData, Generic)

-- | Show instance. It's important that these follow the SMTLib names.
instance Show OvOp where
  show (PlusOv signed) = "bv" ++ (if signed then "s" else "u") ++ "addo"
  show (SubOv  signed) = "bv" ++ (if signed then "s" else "u") ++ "subo"
  show (MulOv  signed) = "bv" ++ (if signed then "s" else "u") ++ "mulo"
  show DivOv           = "bvsdivo" -- This is confusing, the division is called bvsdivo, but negation is bvnego
  show NegOv           = "bvnego"  -- But SMTLib's choice is deliberate: https://groups.google.com/u/0/g/smt-lib/c/J4D99wT0aKI

-- | String operations.
data StrOp = StrStrToNat     -- ^ Retrieve integer encoded by string @s@ (ground rewriting only)
           | StrNatToStr     -- ^ Retrieve string encoded by integer @i@ (ground rewriting only)
           | StrToCode       -- ^ Equivalent to Haskell's ord
           | StrFromCode     -- ^ Equivalent to Haskell's chr
           | StrInRe RegExp  -- ^ Check if string is in the regular expression
           deriving (Eq, Ord, G.Data, NFData, Generic)

-- | Regular-expression operators. The only thing we can do is to compare for equality/disequality.
data RegExOp = RegExEq  RegExp RegExp
             | RegExNEq RegExp RegExp
             deriving (Eq, Ord, G.Data, NFData, Generic)

-- | Regular expressions. Note that regular expressions themselves are
-- concrete, but the 'Data.SBV.RegExp.match' function from the 'Data.SBV.RegExp.RegExpMatchable' class
-- can check membership against a symbolic string/character. Also, we
-- are preferring a datatype approach here, as opposed to coming up with
-- some string-representation; there are way too many alternatives
-- already so inventing one isn't a priority. Please get in touch if you
-- would like a parser for this type as it might be easier to use.
data RegExp = Literal String       -- ^ Precisely match the given string
            | All                  -- ^ Accept every string
            | AllChar              -- ^ Accept every single character
            | None                 -- ^ Accept no strings
            | Range Char Char      -- ^ Accept range of characters
            | Conc  [RegExp]       -- ^ Concatenation; the empty list matches exactly the empty string
            | KStar RegExp         -- ^ Kleene Star: Zero or more
            | KPlus RegExp         -- ^ Kleene Plus: One or more
            | Opt   RegExp         -- ^ Zero or one
            | Comp  RegExp         -- ^ Complement of regular expression
            | Diff  RegExp RegExp  -- ^ Difference of regular expressions
            | Loop  Int Int RegExp -- ^ From @n@ repetitions to @m@ repetitions; requires @0 <= n <= m@
            | Power Int     RegExp -- ^ Exactly @n@ repetitions, i.e., nth power; requires @n >= 0@
            | Union [RegExp]       -- ^ Union of regular expressions
            | Inter RegExp RegExp  -- ^ Intersection of regular expressions
            deriving (Eq, Ord, G.Data, Generic, NFData)

-- | With overloaded strings, we can have direct literal regular expressions.
instance IsString RegExp where
  fromString = Literal

-- | Regular expressions as a 'Num' instance. Note that only some operations make sense and
-- not in the most obvious way. For instance, we would typically expect @a - b@ to be the
-- same as @a + negate b@, but that equality does not hold in general. So, use the @Num@
-- instance only as constructing syntax, not doing algebraic manipulations.
instance Num RegExp where
  -- flatten the concats to make them simpler
  Conc xs * y = Conc (xs ++ [y])
  x * Conc ys = Conc (x  :  ys)
  x * y       = Conc [x, y]

  -- flatten the unions to make them simpler
  Union xs + y = Union (xs ++ [y])
  x + Union ys = Union (x  : ys)
  x + y        = Union [x, y]

  x - y = Diff x y

  abs         = error "Num.RegExp: no abs method"
  signum      = error "Num.RegExp: no signum method"

  fromInteger x
    | x == 0    = None
    | x == 1    = Literal ""   -- Unit for concatenation is the empty string
    | True      = error $ "Num.RegExp: Only 0 and 1 makes sense as a reg-exp, no meaning for: " ++ show x

  negate = Comp

-- | Convert a reg-exp to a Haskell-like string
instance Show RegExp where
  show r = validateRegExp r `seq` T.unpack (regExpToText (T.pack . show) r)

-- | Reject invalid repetition bounds throughout a regex, even in branches
-- that literal matching could skip. Sharing this check keeps literal matching
-- and SMT serialization consistent without constructing text during folding.
validateRegExp :: RegExp -> ()
validateRegExp (Literal _) = ()
validateRegExp All         = ()
validateRegExp AllChar     = ()
validateRegExp None        = ()
validateRegExp (Range _ _) = ()
validateRegExp (Conc rs)   = foldr (seq . validateRegExp) () rs
validateRegExp (KStar r)   = validateRegExp r
validateRegExp (KPlus r)   = validateRegExp r
validateRegExp (Opt r)     = validateRegExp r
validateRegExp (Comp r)    = validateRegExp r
validateRegExp (Diff a b)  = validateRegExp a `seq` validateRegExp b
validateRegExp (Loop lo hi r)
  | lo >= 0, hi >= lo     = validateRegExp r
  | True                 = error $ "Invalid regular-expression Loop with arguments: " ++ show (lo, hi)
validateRegExp (Power n r)
  | n >= 0               = validateRegExp r
  | True                 = error $ "Invalid regular-expression Power with arguments: " ++ show n
validateRegExp (Union rs)  = foldr (seq . validateRegExp) () rs
validateRegExp (Inter a b) = validateRegExp a `seq` validateRegExp b

-- | Convert a reg-exp to a SMT-lib acceptable representation
regExpToSMTString :: RegExp -> Text
regExpToSMTString r = validateRegExp r `seq` regExpToText (\s -> "\"" <> T.pack (stringToQFS s) <> "\"") r

-- | Convert a RegExp to text, parameterized by how strings are converted
regExpToText :: (String -> Text) -> RegExp -> Text
regExpToText fs (Literal s)       = "(str.to_re " <> fs s <> ")"
regExpToText _  All               = "re.all"
regExpToText _  AllChar           = "re.allchar"
regExpToText _  None              = "re.nostr"
regExpToText fs (Range ch1 ch2)   = "(re.range " <> fs [ch1] <> " " <> fs [ch2] <> ")"
regExpToText fs (Conc [])         = regExpToText fs (Literal "")
regExpToText fs (Conc [x])        = regExpToText fs x
regExpToText fs (Conc xs)         = "(re.++ " <> T.unwords (map (regExpToText fs) xs) <> ")"
regExpToText fs (KStar r)         = "(re.* " <> regExpToText fs r <> ")"
regExpToText fs (KPlus r)         = "(re.+ " <> regExpToText fs r <> ")"
regExpToText fs (Opt   r)         = "(re.opt " <> regExpToText fs r <> ")"
regExpToText fs (Comp  r)         = "(re.comp " <> regExpToText fs r <> ")"
regExpToText fs (Diff  r1 r2)     = "(re.diff " <> regExpToText fs r1 <> " " <> regExpToText fs r2 <> ")"
regExpToText fs (Loop lo hi r)    = "((_ re.loop " <> showText lo <> " " <> showText hi <> ") " <> regExpToText fs r <> ")"
regExpToText fs (Power n r)       = regExpToText fs (Loop n n r)
regExpToText fs (Inter r1 r2)     = "(re.inter " <> regExpToText fs r1 <> " " <> regExpToText fs r2 <> ")"
regExpToText _  (Union [])        = "re.nostr"
regExpToText fs (Union [x])       = regExpToText fs x
regExpToText fs (Union xs)        = "(re.union " <> T.unwords (map (regExpToText fs) xs) <> ")"

-- | Show instance for @StrOp@. Note that the mapping here is important to match the SMTLib equivalents.
instance Show StrOp where
  show StrStrToNat = "str.to_int"    -- NB. SMTLib uses "int" here though only nats are supported
  show StrNatToStr = "str.from_int"  -- NB. SMTLib uses "int" here though only nats are supported
  show StrToCode   = "str.to_code"
  show StrFromCode = "str.from_code"
  -- Note the breakage here with respect to argument order. We fix this explicitly later.
  show (StrInRe s) = "str.in_re " ++ T.unpack (regExpToSMTString s)

-- | Show instance for @RegExOp@.
instance Show RegExOp where
  show (RegExEq  r1 r2) = "(= "        ++ T.unpack (regExpToSMTString r1) ++ " " ++ T.unpack (regExpToSMTString r2) ++ ")"
  show (RegExNEq r1 r2) = "(distinct " ++ T.unpack (regExpToSMTString r1) ++ " " ++ T.unpack (regExpToSMTString r2) ++ ")"

-- | A lambda's canonical SMT-Lib representation, optionally accompanied by
-- the expression DAG from which it was rendered. The structured form lets
-- non-SMT backends consume lambdas without parsing SMT-Lib.
data SMTLambda = SMTLambdaValue T.Text (Maybe LambdaInfo)
               deriving (G.Data, Generic)

-- | Compatibility constructor and pattern for an SMT-text-only lambda. The
-- pattern also matches lambdas carrying retained backend metadata.
pattern SMTLambda :: T.Text -> SMTLambda
pattern SMTLambda textValue <- (smtLambdaText -> textValue)
  where SMTLambda textValue = SMTLambdaValue textValue Nothing

{-# COMPLETE SMTLambda #-}

-- | Construct a lambda with both its canonical SMT-Lib text and retained
-- expression DAG.
smtLambdaWithInfo :: T.Text -> LambdaInfo -> SMTLambda
smtLambdaWithInfo textValue lambdaInfo = SMTLambdaValue textValue (Just lambdaInfo)

-- | Compare lambdas by their canonical SMT-Lib representation. The retained
-- DAG is backend metadata and does not affect symbolic identity.
instance Eq SMTLambda where
  left == right = smtLambdaText left == smtLambdaText right

-- | Order lambdas by their canonical SMT-Lib representation. The retained
-- DAG is backend metadata and does not affect symbolic identity.
instance Ord SMTLambda where
  compare left right = compare (smtLambdaText left) (smtLambdaText right)

-- | Fully evaluate both the canonical text and any retained expression DAG.
instance NFData SMTLambda where
  rnf (SMTLambdaValue textValue lambdaInfo) = rnf textValue `seq` rnf lambdaInfo

-- | Return the canonical SMT-Lib rendering of a lambda.
smtLambdaText :: SMTLambda -> T.Text
smtLambdaText (SMTLambdaValue textValue _) = textValue

-- | Return a lambda's retained expression DAG when it was constructed by
-- SBV rather than directly from an SMT-Lib string.
smtLambdaInfo :: SMTLambda -> Maybe LambdaInfo
smtLambdaInfo (SMTLambdaValue _ lambdaInfo) = lambdaInfo

-- | Simple show instance for SMTLambda
instance Show SMTLambda where
  show = T.unpack . smtLambdaText

-- | Sequence operations. Indexed by the element kind.
data SeqOp = SeqLen      Kind
           | SeqConcat   Kind
           | SeqNth      Kind
           | SeqUnit     Kind
           | SeqSubseq   Kind
           | SeqIndexOf  Kind
           | SeqContains Kind
           | SeqPrefixOf Kind
           | SeqSuffixOf Kind
           | SeqReplace  Kind
  deriving (Eq, Ord, G.Data, NFData, Generic)

-- | Pick the correct operator
pickSeqOp :: Kind -> String -> String -> String
pickSeqOp KChar st _  = st
pickSeqOp _     _  sq = sq

-- | Show instance for SeqOp. Again, mapping is important.
instance Show SeqOp where
  show (SeqLen      k) = pickSeqOp k "str.len"      "seq.len"
  show (SeqConcat   k) = pickSeqOp k "str.++"       "seq.++"
  show (SeqNth      _) = "seq.nth"
  show (SeqUnit     _) = "seq.unit"
  show (SeqSubseq   k) = pickSeqOp k "str.substr"   "seq.extract"
  show (SeqIndexOf  k) = pickSeqOp k "str.indexof"  "seq.indexof"
  show (SeqContains k) = pickSeqOp k "str.contains" "seq.contains"
  show (SeqPrefixOf k) = pickSeqOp k "str.prefixof" "seq.prefixof"
  show (SeqSuffixOf k) = pickSeqOp k "str.suffixof" "seq.suffixof"
  show (SeqReplace  k) = pickSeqOp k "str.replace"  "seq.replace"

-- | Set operations.
data SetOp = SetEqual
           | SetMember
           | SetInsert
           | SetDelete
           | SetIntersect
           | SetUnion
           | SetSubset
           | SetDifference
           | SetComplement
        deriving (Eq, Ord, G.Data, NFData, Generic)

-- The show instance for 'SetOp' is merely for debugging, we map them separately so
-- the mapped strings are less important here.
instance Show SetOp where
  show SetEqual      = "=="
  show SetMember     = "Set.member"
  show SetInsert     = "Set.insert"
  show SetDelete     = "Set.delete"
  show SetIntersect  = "Set.intersect"
  show SetUnion      = "Set.union"
  show SetSubset     = "Set.subset"
  show SetDifference = "Set.difference"
  show SetComplement = "Set.complement"

-- Show instance for 'Op'. Note that this is largely for debugging purposes, not used
-- for being read by any tool.
instance Show Op where
  show Plus          = "+"
  show Times         = "*"
  show Minus         = "-"
  show UNeg          = "-"
  show Abs           = "abs"
  show Quot          = "quot"
  show Rem           = "rem"
  show (Equal True)  = "==="
  show (Equal False) = "=="
  show Implies       = "=>"
  show NotEqual      = "/="
  show LessThan      = "<"
  show GreaterThan   = ">"
  show LessEq        = "<="
  show GreaterEq     = ">="
  show Ite           = "if_then_else"
  show And           = "&"
  show Or            = "|"
  show XOr           = "^"
  show Not           = "~"
  show Shl           = "<<"
  show Shr           = ">>"

  show (Rol i) = "<<<" ++ show i
  show (Ror i) = ">>>" ++ show i

  show (Divides n)    = "(_ divisible "   ++ show n ++ ")"
  show (Extract i j)  = "choose [" ++ show i ++ ":" ++ show j ++ "]"
  show Join           = "#"
  show (ZeroExtend n) = "(_ zero_extend " ++ show n ++ ")"
  show (SignExtend n) = "(_ sign_extend " ++ show n ++ ")"

  show (LkUp (ti, at, rt, l) i e)
        = "lookup(" ++ tinfo ++ ", " ++ show i ++ ", " ++ show e ++ ")"
        where tinfo = "table" ++ show ti ++ "(" ++ show at ++ " -> " ++ show rt ++ ", " ++ show l ++ ")"

  show (KindCast fr to)     = "cast_" ++ show fr ++ "_" ++ show to
  show (Uninterpreted i)    = "[uninterpreted] " ++ T.unpack i
  show (QuantifiedBool i)   = "[quantified boolean] " ++ T.unpack i
  show (SpecialRelOp _ op)  = show op

  show (CError _ reason) = reason

  show (Label s)            = "[label] " ++ s

  show (IEEEFP w)           = show w

  show (NonLinear w)        = showNROp DReal w -- Just use DReal here, only used for debugging

  show (PseudoBoolean p)    = show p

  show (OverflowOp o)       = show o

  show (StrOp s)            = show s
  show (RegExOp s)          = show s
  show (SeqOp s)            = show s
  show (SetOp s)            = show s

  show (TupleConstructor   0) = "mkSBVTuple0"
  show (TupleConstructor   n) = "mkSBVTuple" ++ show n
  show (TupleAccess      i n) = "proj_" ++ show i ++ "_SBVTuple" ++ show n

  show RationalConstructor    = "SBV.Rational"

  show (ADTOp (ADTConstructor nm _)) = T.unpack nm
  show (ADTOp (ADTTester      nm _)) = T.unpack nm
  show (ADTOp (ADTAccessor    nm _ _)) = T.unpack nm

  show (ArrayInit k)          = case k of
                                  Left (a, b) -> "const-array[" ++ show a ++ " -> " ++ show b ++ "]"
                                  Right s     -> show s
  show ReadArray              = "select"
  show WriteArray             = "store"

-- | Quantifiers: forall or exists. Note that we allow arbitrary nestings.
data Quantifier = ALL | EX deriving (Eq, G.Data)

-- | Show instance for 'Quantifier'
instance Show Quantifier where
  show ALL = "Forall"
  show EX  = "Exists"

-- | Which context is this variable being created?
data VarContext = NonQueryVar (Maybe Quantifier)  -- in this case, it can be quantified
                | QueryVar                        -- in this case, it is always existential

-- | Are there any existential quantifiers?
needsExistentials :: [Quantifier] -> Bool
needsExistentials = (EX `elem`)

-- | A simple type for SBV computations, used mainly for uninterpreted constants.
-- We keep track of the signedness/size of the arguments. A non-function will
-- have just one entry in the list.
newtype SBVType = SBVType [Kind]
                deriving (Eq, Ord, G.Data)

instance Show SBVType where
  show (SBVType []) = error "SBV: internal error, empty SBVType"
  show (SBVType xs) = intercalate " -> " $ map show xs

-- | A symbolic expression
data SBVExpr = SBVApp !Op ![SV]
             deriving (Eq, Ord, G.Data)

-- | To improve hash-consing, take advantage of commutative operators by
-- reordering their arguments. In generated C, the left operand of a
-- Boolean And/Or guards the right one, including after simplifying an ite.
-- Keep that order in the hash-consing key as well as in the emitted DAG.
reorder :: Bool -> SBVExpr -> SBVExpr
reorder shortCircuit s@(SBVApp op args)
  | [a, b] <- args, isCommutative op, a > b = SBVApp op [b, a]
  | True                                    = s
  where isCommutative :: Op -> Bool
        isCommutative And = not shortCircuit
        isCommutative Or  = not shortCircuit
        isCommutative o   = o `elem` [Plus, Times, Equal True, Equal False, NotEqual, XOr]

-- Show instance for 'SBVExpr'. Again, only for debugging purposes.
instance Show SBVExpr where
  show (SBVApp Ite [t, a, b])           = unwords ["if", show t, "then", show a, "else", show b]
  show (SBVApp Shl     [a, i])          = unwords [show a, "<<", show i]
  show (SBVApp Shr     [a, i])          = unwords [show a, ">>", show i]
  show (SBVApp (Rol i) [a])             = unwords [show a, "<<<", show i]
  show (SBVApp (Ror i) [a])             = unwords [show a, ">>>", show i]
  show (SBVApp (PseudoBoolean pb) args) = unwords (show pb : map show args)
  show (SBVApp (OverflowOp op)    args) = unwords (show op : map show args)

  show (SBVApp op args) | showOpInfix op, length args == 2 = unwords (map show (take 1 args) ++ show op : map show (drop 1 args))
                        | True                             = unwords (show op : map show args)

-- | Should we display this Op infix?
showOpInfix :: Op -> Bool
showOpInfix = (`elem` infixOps)
  where infixOps = [ Plus, Times, Minus, Quot, Rem, Implies
                   , Equal True, Equal False, NotEqual, LessThan, GreaterThan, LessEq, GreaterEq
                   , And, Or, XOr, Join
                   ]

-- | A program is a sequence of assignments
newtype SBVPgm = SBVPgm {pgmAssignments :: S.Seq (SV, SBVExpr)}
               deriving G.Data

-- | Helper synonym for text, in case we switch to something else later.
type Name = T.Text

-- | t'NamedSymVar' pairs symbolic values and user given/automatically generated names
data NamedSymVar = NamedSymVar !SV !Name
                 deriving (Show, Generic, G.Data)

-- | For comparison purposes, we simply use the SV and ignore the name
instance Eq NamedSymVar where
  (==) (NamedSymVar l _) (NamedSymVar r _) = l == r

instance Ord NamedSymVar where
  compare (NamedSymVar l _) (NamedSymVar r _) = compare l r

-- | Convert to a named symvar, from text
toNamedSV :: SV -> Name -> NamedSymVar
toNamedSV = NamedSymVar

-- | Get the SV from a named sym var
getSV :: NamedSymVar -> SV
getSV (NamedSymVar s _) = s

-- | Get the user-name typed value from named sym var
getUserName :: NamedSymVar -> Name
getUserName (NamedSymVar _ nm) = nm

-- | Get the string typed value from named sym var
getUserName' :: NamedSymVar -> String
getUserName' = T.unpack . getUserName

-- | Style of optimization. Note that in the pareto case the user is allowed
-- to specify a max number of fronts to query the solver for, since there might
-- potentially be an infinite number of them and there is no way to know exactly
-- how many ahead of time. If 'Nothing' is given, SBV will possibly loop forever
-- if the number is really infinite.
data OptimizeStyle = Lexicographic      -- ^ Objectives are optimized in the order given, earlier objectives have higher priority.
                   | Independent        -- ^ Each objective is optimized independently.
                   | Pareto (Maybe Int) -- ^ Objectives are optimized according to pareto front: That is, no objective can be made better without making some other worse.
                   deriving (Eq, Show)

-- | Penalty for a soft-assertion. The default penalty is @1@, with all soft-assertions belonging
-- to the same objective goal. A positive weight and an optional group can be provided by using
-- the v'Penalty' constructor.
data Penalty = DefaultPenalty                  -- ^ Default: Penalty of @1@ and no group attached
             | Penalty Rational (Maybe String) -- ^ Penalty with a weight and an optional group
             deriving Show

-- | Objective of optimization. We can minimize, maximize, or give a soft assertion with a penalty
-- for not satisfying it.
data Objective a = Minimize          String a         -- ^ Minimize this metric
                 | Maximize          String a         -- ^ Maximize this metric
                 | AssertWithPenalty String a Penalty -- ^ A soft assertion, with an associated penalty
                 deriving (Show, Functor)

-- | The name of the objective
objectiveName :: Objective a -> String
objectiveName (Minimize          s _)   = s
objectiveName (Maximize          s _)   = s
objectiveName (AssertWithPenalty s _ _) = s

-- | Which result can be read in the current solver context.
data ModelState = NeedsCheck | NewDeclarations | AwaitingCheck | Checked CheckSatResult | AfterOptimize
                | AwaitingAbduct | HasAbduct

-- | The state we keep track of as we interact with the solver
data QueryState = QueryState { queryAsk                 :: Maybe Int -> Text -> IO String
                             , querySend                :: Maybe Int -> Text -> IO ()
                             , queryRetrieveResponse    :: Maybe Int -> IO String
                             , queryLog                 :: [Text] -> IO ()
                             , queryConfig              :: SMTConfig
                             , queryTerminate           :: Maybe C.SomeException -> IO ()
                             , queryTimeOutValue        :: Maybe Int
                             , queryAssertionStackDepth :: !Int
                             , queryObjectives          :: [Objective (SV, SV)] -- ^ Goals registered with this solver. Some queries, such as safe, ignore declared goals.
                             , queryDeclAssertions      :: [(Int, [Text])]   -- ^ Assertions that came with declarations and definitions made in an assertion frame, with the
                                                                             -- depth of that frame. These need to be put back when the frame is popped, since what they are about survives.
                             , queryNextNode            :: !Int              -- ^ First node number outside the last batch submitted to the solver.
                             , queryDefinitionsSent     :: !Int              -- ^ How many of the constraints in @progDefinitions@ we have accounted for.
                             }

-- | Computations which support query operations.
class Monad m => MonadQuery m where
  queryState :: m State

  default queryState :: (MonadTrans t, MonadQuery m', m ~ t m') => m State
  queryState = lift queryState

instance MonadQuery m             => MonadQuery (ExceptT e m)
instance MonadQuery m             => MonadQuery (MaybeT m)
instance MonadQuery m             => MonadQuery (ReaderT r m)
instance MonadQuery m             => MonadQuery (SS.StateT s m)
instance MonadQuery m             => MonadQuery (LS.StateT s m)
instance (MonadQuery m, Monoid w) => MonadQuery (SW.WriterT w m)
instance (MonadQuery m, Monoid w) => MonadQuery (LW.WriterT w m)

-- | A query is a user-guided mechanism to directly communicate and extract
-- results from the solver. A generalization of 'Data.SBV.Query'.
newtype QueryT m a = QueryT { runQueryT :: ReaderT State m a }
    deriving newtype (Applicative, Functor, Monad, MonadIO, MonadTrans, MonadError e, MonadState s, MonadWriter w)

instance Monad m => MonadQuery (QueryT m) where
  queryState = QueryT ask

mapQueryT :: (ReaderT State m a -> ReaderT State n b) -> QueryT m a -> QueryT n b
mapQueryT f = QueryT . f . runQueryT
{-# INLINE mapQueryT #-}

-- Have to define this one by hand, because we use ReaderT in the implementation
instance MonadReader r m => MonadReader r (QueryT m) where
  ask = lift ask
  local f = mapQueryT $ mapReaderT $ local f

-- | A query is a user-guided mechanism to directly communicate and extract
-- results from the solver.
type Query = QueryT IO

instance MonadSymbolic Query where
   symbolicEnv = queryState

instance NFData OptimizeStyle where
   rnf x = x `seq` ()

instance NFData Penalty where
   rnf DefaultPenalty  = ()
   rnf (Penalty p mbs) = rnf p `seq` rnf mbs

instance NFData a => NFData (Objective a) where
   rnf (Minimize          s a)   = rnf s `seq` rnf a
   rnf (Maximize          s a)   = rnf s `seq` rnf a
   rnf (AssertWithPenalty s a p) = rnf s `seq` rnf a `seq` rnf p

-- | A result can either produce something at the top or as a lambda/constraint. Distinguish by inputs
data ResultInp = ResultTopInps ([NamedSymVar], [NamedSymVar])  -- user inputs -- trackers
               | ResultLamInps [(Quantifier, NamedSymVar)]     -- for constraints, we can have quantifiers
               deriving G.Data

instance NFData ResultInp where
   rnf (ResultTopInps xs) = rnf xs
   rnf (ResultLamInps xs) = rnf xs

-- | Several data about the program
data ProgInfo = ProgInfo { hasQuants         :: !Bool
                         , progSpecialRels   :: ![SpecialRelOp]
                         , progTransClosures :: ![(String, String)]
                         , progArrayChecks   :: !(Either Kind KindSet) -- ^ First unsupported type, or concrete types already checked.
                         , progValidity      :: !(Map.Map Kind ([Kind], [Kind])) -- ^ Recursive ADT predicates, see 'validityInstances'.
                         , progDefinitions   :: ![SV]     -- ^ Constraints that define values, see 'definingConstraint'. In the order they were made.
                         , progAssertGroups  :: ![(Int, SV)] -- ^ In C, number of preceding constraints and first failing assertion (zero for success).
                         }
                         deriving G.Data

instance NFData ProgInfo where
   rnf (ProgInfo a b c d e f g) = rnf a `seq` rnf b `seq` rnf c `seq` rnf d `seq` rnf e `seq` rnf f `seq` rnf g

deriving instance G.Data CallStack
deriving instance G.Data SrcLoc

-- | Result of running a symbolic computation
data Result = Result { progInfo       :: ProgInfo                                     -- ^ various info we collect about the program
                     , reskinds       :: Set.Set Kind                                 -- ^ kinds used in the program
                     , resTraces      :: [(String, CV)]                               -- ^ quick-check counterexample information (if any)
                     , resObservables :: [(String, CV -> Bool, SV)]                   -- ^ observable expressions (part of the model)
                     , resUISegs      :: [(String, [String])]                         -- ^ uninterpreted code segments
                     , resParams      :: ResultInp                                    -- ^ top-inputs or lambda params
                     , resConsts      :: (CnstMap, [(SV, CV)])                        -- ^ constants
                     , resTables      :: [((Int, Kind, Kind), [SV])]                  -- ^ tables (automatically constructed) (tableno, index-type, result-type) elts
                     , resUIConsts    :: [(String, (Bool, Maybe [String], SBVType))]  -- ^ uninterpreted constants
                     , resDefinitions :: [(String, (SMTDef, SBVType))]                -- ^ definitions created via smtFunction
                     , resAsgns       :: SBVPgm                                       -- ^ assignments
                     , resConstraints :: S.Seq (Bool, [(String, String)], SV)         -- ^ additional constraints (boolean)
                     , resAssertions  :: [(String, Maybe CallStack, SV)]              -- ^ assertions
                     , resOutputs     :: [SV]                                         -- ^ outputs
                     }
                     deriving G.Data

-- Show instance for 'Result'. Only for debugging purposes.
instance Show Result where
  -- If there's nothing interesting going on, just print the constant. Note that the
  -- definition of interesting here is rather subjective; but essentially if we reduced
  -- the result to a single constant already, without any reference to anything.
  show Result{resConsts=(_, cs), resOutputs=[r]}
    | Just c <- r `lookup` cs
    = show c
  show (Result _ kinds _ _ cgs params (_, cs) ts uis defns xs cstrs asserts os) = intercalate "\n" $
                   (if null usorts then [] else "SORTS" : map ("  " ++) usorts)
                ++ (case params of
                      ResultTopInps (i, t) -> "INPUTS" : map shn i ++ (if null t then [] else "TRACKER VARS" : map shn t)
                      ResultLamInps qs     -> "LAMBDA-CONSTRAINT PARAMS" : map shq qs
                   )
                ++ ["CONSTANTS"]
                ++ concatMap shc cs
                ++ ["TABLES"]
                ++ map sht ts
                ++ ["UNINTERPRETED CONSTANTS"]
                ++ map shui uis
                ++ ["USER GIVEN CODE SEGMENTS"]
                ++ concatMap shcg cgs
                ++ ["AXIOMS-DEFINITIONS"]
                ++ map show defns
                ++ ["DEFINE"]
                ++ map (\(s, e) -> "  " ++ shs s ++ " = " ++ show e) (F.toList (pgmAssignments xs))
                ++ ["CONSTRAINTS"]
                ++ map (("  " ++) . shCstr) (F.toList cstrs)
                ++ ["ASSERTIONS"]
                ++ map (("  "++) . shAssert) asserts
                ++ ["OUTPUTS"]
                ++ sh2 os
    where sh2 :: Show a => [a] -> [String]
          sh2 = map (("  "++) . show)

          usorts = [s | KADT s _ _ <- filter isUninterpreted (Set.toList kinds)]

          shs sv = show sv ++ " :: " ++ show (swKind sv)

          sht ((i, at, rt), es)  = "  Table " ++ show i ++ " : " ++ show at ++ "->" ++ show rt ++ " = " ++ show es

          shc (sv, cv)
            | sv == falseSV || sv == trueSV
            = []
            | True
            = ["  " ++ show sv ++ " = " ++ show cv]

          shcg (s, ss) = ("Variable: " ++ s) : map ("  " ++) ss

          shn (NamedSymVar sv nm) = "  " ++ ni ++ " :: " ++ show (swKind sv) ++ alias
            where ni = show sv

                  alias | T.pack ni == nm = ""
                        | True              = ", aliasing " ++ show nm

          shq (q, v) = shn v ++ ", " ++ if q == ALL then "universal" else "existential"

          shui (nm, t) = "  [uninterpreted] " ++ nm ++ " :: " ++ show t

          shCstr (isSoft, [], c)               = soft isSoft ++ show c
          shCstr (isSoft, [(":named", nm)], c) = soft isSoft ++ nm ++ ": " ++ show c
          shCstr (isSoft, attrs, c)            = soft isSoft ++ show c ++ " (attributes: " ++ show attrs ++ ")"

          soft True  = "[SOFT] "
          soft False = ""

          shAssert (nm, stk, p) = "  -- assertion: " ++ nm ++ " " ++ maybe "[No location]"
                prettyCallStack
                stk ++ ": " ++ show p

-- | Expression map, used for hash-consing
type ExprMap = Map.Map SBVExpr SV

-- | Constants are stored in a map, for hash-consing.
type CnstMap = Map.Map CV SV

-- | Kinds used in the program; used for determining the final SMT-Lib logic to pick
type KindSet = Set.Set Kind

-- | Tables generated during a symbolic run
type TableMap = Map.Map (Kind, Kind, [SV]) Int

-- | Uninterpreted-constants generated during a symbolic run
type UIMap = Map.Map String (Bool, Maybe [String], SBVType)   -- If Bool is true, then this is a curried function

-- | Code-segments for Uninterpreted-constants, as given by the user
type CgMap = Map.Map String [String]

-- | Cached values, implementing sharing
type Cache a = IMap.IntMap [(StableName (State -> IO SV), a)]

-- Only safe and C generation need to replay the checks of a shared value.
-- Cache the checks relative to entry, before any enclosing branch guards.
data SVCache = ValueCache (IORef (Cache SV))
             | CheckedCache (IORef (Cache (SV, ISet.IntSet))) Checks

-- A check is identified by its index in the sequence. A branch refers
-- only to earlier checks, and counts as one check in its parent.
data Checks = Checks { currentChecks     :: IORef ISet.IntSet
                     , checkNodes        :: IORef (S.Seq Check)
                     , beforeConstraints :: IORef [(Int, ISet.IntSet)]
                     }

data Check = Assertion (String, Maybe CallStack, SV)
           | Branch SV ISet.IntSet ISet.IntSet ISet.IntSet -- test, common, then-only, else-only

-- | Closures already checked for one SMT function. Stable-name hashes can
-- collide and can be reused after GC, so keep the names in each bucket.
type VerifiedClosures = IMap.IntMap [StableName (State -> Kind -> IO SMTDef)]

-- | Stage of an interactive run
data IStage = ISetup        -- Before we initiate contact.
            | ISafe         -- In the context of a safe/safeWith call
            | IRun          -- After the contact is started

-- | Are we checking safety
isSafetyCheckingIStage :: IStage -> Bool
isSafetyCheckingIStage s = case s of
                             ISetup -> False
                             ISafe  -> True
                             IRun   -> False

-- | Are we in setup?
isSetupIStage :: IStage -> Bool
isSetupIStage s = case s of
                   ISetup -> True
                   ISafe  -> False
                   IRun   -> True

-- | Are we in a run?
isRunIStage :: IStage -> Bool
isRunIStage s = case s of
                  ISetup -> False
                  ISafe  -> False
                  IRun   -> True

-- | Different means of running a symbolic piece of code
data SBVRunMode = SMTMode QueryContext IStage Bool SMTConfig   -- ^ In regular mode, with a stage. Bool is True if this is SAT.
                | CodeGen                                      -- ^ Code generation mode.
                | LambdaGen (Maybe Int)                        -- ^ Inside a lambda-expression at level. If Nothing, then closed lambda.
                | Concrete (Maybe (Bool, [(NamedSymVar, CV)])) -- ^ Concrete simulation mode, with given environment if any. If Nothing: Random.

-- Show instance for SBVRunMode; debugging purposes only
instance Show SBVRunMode where
   show (SMTMode qc ISetup True  _)  = "Satisfiability setup (" ++ show qc ++ ")"
   show (SMTMode qc ISafe  True  _)  = "Safety setup (" ++ show qc ++ ")"
   show (SMTMode qc IRun   True  _)  = "Satisfiability (" ++ show qc ++ ")"
   show (SMTMode qc ISetup False _)  = "Proof setup (" ++ show qc ++ ")"
   show (SMTMode qc ISafe  False _)  = error $ "ISafe-False is not an expected/supported combination for SBVRunMode! (" ++ show qc ++ ")"
   show (SMTMode qc IRun   False _)  = "Proof (" ++ show qc ++ ")"
   show CodeGen                      = "Code generation"
   show LambdaGen{}                  = "Lambda generation"
   show (Concrete Nothing)           = "Concrete evaluation with random values"
   show (Concrete (Just (True, _)))  = "Concrete evaluation during model validation for sat"
   show (Concrete (Just (False, _))) = "Concrete evaluation during model validation for prove"

-- | Is this a CodeGen run? (i.e., generating code)
isCodeGenMode :: State -> IO Bool
isCodeGenMode State{runMode} = do rm <- readIORef runMode
                                  pure $ case rm of
                                           Concrete{}  -> False
                                           SMTMode{}   -> False
                                           LambdaGen{} -> False
                                           CodeGen     -> True

-- | The state in query mode, i.e., additional context
data IncState = IncState { rNewInps          :: IORef [NamedSymVar]   -- always existential!
                         , rNewKinds         :: IORef KindSet
                         , rNewConsts        :: IORef CnstMap
                         , rNewTbls          :: IORef TableMap
                         , rNewUIs           :: IORef UIMap
                         , rNewDefns         :: IORef (Map.Map String (SMTDef, SBVType))
                         , rNewMeasureChecks :: IORef [(String, Bool, SMTConfig -> IO ())]
                         , rNewAsgns         :: IORef SBVPgm
                         , rNewConstraints   :: IORef (S.Seq (Bool, [(String, String)], SV))
                         }

-- | Get a new IncState
newIncState :: IO IncState
newIncState = do
        is    <- newIORef []
        ks    <- newIORef Set.empty
        nc    <- newIORef Map.empty
        tm    <- newIORef Map.empty
        ui    <- newIORef Map.empty
        ds    <- newIORef Map.empty
        ms    <- newIORef []
        pgm   <- newIORef (SBVPgm S.empty)
        cstrs <- newIORef S.empty
        pure IncState { rNewInps          = is
                      , rNewKinds         = ks
                      , rNewConsts        = nc
                      , rNewTbls          = tm
                      , rNewUIs           = ui
                      , rNewDefns         = ds
                      , rNewMeasureChecks = ms
                      , rNewAsgns         = pgm
                      , rNewConstraints   = cstrs
                      }

-- | A model read can borrow node numbers for local let bindings. None of
-- its symbolic changes can survive, even when translation succeeds.
data IncMode = Submit | Temporary

-- | Collect one batch of declarations. Restore the enclosing buffer even
-- on failure. If constructing the batch throws, roll back the symbolic
-- changes too: reusing a cached node that never reached the solver is unsafe.
withNewIncState :: IncMode -> State -> (State -> IO a) -> IO (IncState, a)
withNewIncState mode st cont = C.mask $ \restore -> do
        old <- readIORef (rIncState st)
        new <- newIncState
        -- These are snapshots of persistent data structures, not deep copies.
        let saveRef ref = writeIORef ref <$> readIORef ref
            save :: (State -> IORef b) -> IO (IO ())
            save field = saveRef (field st)
            saveCache = case rSVCache st of
                          ValueCache rc -> saveRef rc
                          CheckedCache rc Checks{currentChecks, checkNodes, beforeConstraints}
                                        -> sequence_ <$> sequence [saveRef rc, saveRef currentChecks, saveRef checkNodes, saveRef beforeConstraints]
        rollback <- sequence [ save rProgInfo, save rObservables, save rctr, save freshNameCtr
                             , save rUsedKinds, save rUsedLbls, save rinps, save rConstraints
                             , save rtblMap, save spgm, save rconstMap, save rexprMap, saveCache
                             , save rUIMap, save rUserFuncs, save rNameRoles, save rRelations
                             , save rInfiniteCases, save rCompilingFuncs, save rDefns, save rMeasureChecks
                             , save rFuncLambdaInfos, save rNoTermCheckFunctions, save rAsserts
                             ]
        writeIORef (rIncState st) new
        let cleanup = case mode of
                        Submit    -> C.onException
                        Temporary -> C.finally
        r <- restore (cont st) `cleanup` sequence_ rollback
                               `C.finally` writeIORef (rIncState st) old
        pure (new, r)

-- | User defined inputs
type UserInputs = S.Seq NamedSymVar

-- | Internally declared
type InternInps = S.Seq NamedSymVar

-- | Entire set of names, for faster lookup
type AllInps = Set.Set Name

-- | Inputs as a record of maps and sets. See above type-synonyms for their roles.
data Inputs = Inputs { userInputs   :: !UserInputs
                     , internInputs :: !InternInps
                     , allInputs    :: !AllInps
                     } deriving (Eq,Show)

-- | Inputs to a lambda-abstraction. These are quantified to handle constraints
type LambdaInputs = S.Seq (Quantifier, NamedSymVar)

-- | Semigroup instance; combining according to indexes.
instance Semigroup Inputs where
  (Inputs lui lii lai) <> (Inputs rui rii rai) = Inputs (lui <> rui) (lii <> rii) (lai <> rai)

-- | Monoid instance, we start with no maps.
instance Monoid Inputs where
  mempty = Inputs { userInputs   = mempty
                  , internInputs = mempty
                  , allInputs    = mempty
                  }

-- | Modify the user-inputs field
onUserInputs :: (UserInputs -> UserInputs) -> Inputs -> Inputs
onUserInputs f inp@Inputs{userInputs} = inp{userInputs = f userInputs}

-- | Modify the internal-inputs field
onInternInputs :: (InternInps -> InternInps) -> Inputs -> Inputs
onInternInputs f inp@Inputs{internInputs} = inp{internInputs = f internInputs}

-- | Modify the all-inputs field
onAllInputs :: (AllInps -> AllInps) -> Inputs -> Inputs
onAllInputs f inp@Inputs{allInputs} = inp{allInputs = f allInputs}

-- | Add a new internal input
addInternInput :: SV -> Name -> Inputs -> Inputs
addInternInput sv nm = goAll . goIntern
  where !new = toNamedSV sv nm
        goIntern = onInternInputs (S.|> new)
        goAll    = onAllInputs    (Set.insert nm)

-- | Add a new user input
addUserInput :: SV -> Name -> Inputs -> Inputs
addUserInput sv nm = goAll . goUser
  where !new   = toNamedSV sv nm
        goUser = onUserInputs (S.|> new)        -- add to the end of the sequence
        goAll  = onAllInputs  (Set.insert nm)

-- | Find a user-input from its SV. Note that only level-0 vars
-- can be found this way.
lookupInput :: (a -> SV) -> SV -> S.Seq a -> Maybe a
lookupInput f sv ns
   | l == Just 0 = res
   | True        = Nothing  -- l != Just 0, a lambda var, whether top-level or in a scope, so we ignore
  where
    (_, l, i) = getId (swNodeId sv)
    svs       = f <$> ns
    res       = case S.lookup i ns of -- Nothing on negative Int or Int > length seq
                  Nothing    -> secondLookup
                  x@(Just e) -> if sv == f e then x else secondLookup
                    -- we try the fast lookup first, if the node ids don't match then
                    -- we use the more expensive O (n) to find the index and the elem
    secondLookup = S.elemIndexL sv svs >>= flip S.lookup ns

-- | A defined function/value, optionally retaining its structured expression
-- DAG for consumers other than SMT-Lib.
data SMTDef = SMTDefValue Kind               -- ^ Final kind of the definition (resulting kind, not the params)
                          [String]           -- ^ other definitions it refers to
                          (Maybe Text)       -- ^ parameter string
                          (Int -> Text)      -- ^ Body, in SMTLib syntax, given the tab amount
                          (Maybe LambdaInfo) -- ^ Structured function body, when constructed by SBV
            deriving G.Data

-- | Compatibility constructor and pattern for an SMT-text definition. The
-- pattern also matches definitions carrying retained backend metadata.
pattern SMTDef :: Kind -> [String] -> Maybe Text -> (Int -> Text) -> SMTDef
pattern SMTDef resultKind dependencies parameters body <- SMTDefValue resultKind dependencies parameters body _
  where SMTDef resultKind dependencies parameters body = SMTDefValue resultKind dependencies parameters body Nothing

{-# COMPLETE SMTDef #-}

-- | Attach a structured expression DAG to an SMT definition.
smtDefWithInfo :: SMTDef -> LambdaInfo -> SMTDef
smtDefWithInfo (SMTDefValue resultKind dependencies parameters body _) lambdaInfo
  = SMTDefValue resultKind dependencies parameters body (Just lambdaInfo)

-- | Return a definition's retained expression DAG, when it was constructed by
-- SBV rather than supplied only as SMT-Lib text.
smtDefInfo :: SMTDef -> Maybe LambdaInfo
smtDefInfo (SMTDefValue _ _ _ _ lambdaInfo) = lambdaInfo

-- | For debug purposes
instance Show SMTDef where
  show (SMTDefValue fk frees p body _) = unlines [ "-- User defined function:"
                                                      , "-- Final return type    : " ++ show fk
                                                      , "-- Refers to            : " ++ intercalate ", " frees
                                                      , "-- Parameters           : " ++ maybe "NONE" T.unpack p
                                                      , "-- Body                 : "
                                                      , T.unpack (body 2)
                                                      ]

-- | NFData instance for SMTDef. The body is a function, so we can only force it to WHNF.
instance NFData SMTDef where
  rnf (SMTDefValue fk frees params body lambdaInfo)
    = rnf fk `seq` rnf frees `seq` rnf params `seq` body `seq` rnf lambdaInfo

-- | Compare two SMTDef values for semantic equality.
-- The body is @(Int -> Text)@ where @Int@ is indentation; we compare rendered output at indent 0.
smtDefEq :: SMTDef -> SMTDef -> Bool
smtDefEq (SMTDefValue k1 refs1 params1 body1 _) (SMTDefValue k2 refs2 params2 body2 _)
  = k1 == k2 && refs1 == refs2 && params1 == params2 && body1 0 == body2 0

-- | Error for conflicting smtFunction definitions with the same name.
conflictError :: String -> a
conflictError nm = error $ unlines [ ""
                                   , "*** Data.SBV: Function '" ++ nm ++ "' defined with conflicting bodies."
                                   , "***"
                                   , "*** Two calls to smtFunction (or related) used the name '" ++ nm ++ "'"
                                   , "*** but with different definitions. This would generate conflicting"
                                   , "*** SMTLib define-fun-rec declarations."
                                   , "***"
                                   , "*** Please use a unique name for each distinct function."
                                   ]

-- | What does a user given name stand for? The names of all of the following end up in the same namespace
-- in SMTLib, i.e., two of them that have the same name are the very same symbol for the solver.
data NameRole = FreeName     -- ^ An uninterpreted constant or function
              | DefinedName  -- ^ A function with a definition, via @smtFunction@ and friends
              | ChosenName   -- ^ A value picked by @some@
              deriving Eq

-- | Note down what a name stands for, making sure that it isn't already used in a different role. If we
-- allowed this, a property of a defined function, or of a value picked by @some@, would turn into a property of an
-- uninterpreted value that happens to have the same name; which is supposed to be arbitrary. The name
-- should be the one that is used in SMTLib, i.e., including any decorations we add.
claimName :: State -> NameRole -> String -> IO ()
claimName st role nm = do
   roles <- readIORef (rNameRoles st)
   case key `Map.lookup` roles of
     Nothing           -> modifyState st rNameRoles (Map.insert key role) (pure ())
     Just old
       | old == role   -> pure ()
       | True          -> error $ unlines [ ""
                                          , "*** Data.SBV: The name " ++ show nm ++ " is used in two different roles:"
                                          , "***"
                                          , "***   First : " ++ sh old
                                          , "***   Then  : " ++ sh role
                                          , "***"
                                          , "*** These would be the same symbol for the solver. Please use a different name."
                                          ]
  where key = barify nm

        sh FreeName    = "As an uninterpreted constant or function"
        sh DefinedName = "As a function with a definition"
        sh ChosenName  = "As a value picked by a call to some"

-- | Structured information about a compiled lambda body, used for measure
-- verification and by backends that should not parse its SMT-Lib rendering.
data LambdaInfo = LambdaInfo
  { liAssignments :: S.Seq (SV, SBVExpr)        -- ^ The expression DAG
  , liParams      :: [(Quantifier, SV)]          -- ^ Formal parameters with quantifier
  , liOutput      :: SV                          -- ^ The output node
  , liConsts      :: [(SV, CV)]                  -- ^ Constants used
  , liTables      :: [((Int, Kind, Kind), [SV])] -- ^ Finite lookup tables used by the body
  } deriving G.Data

-- | Fully evaluate the retained pieces of a compiled lambda body.
instance NFData LambdaInfo where
  rnf LambdaInfo{liAssignments, liParams, liOutput, liConsts, liTables}
    = rnf liAssignments `seq` rnf liParams `seq` rnf liOutput `seq` rnf liConsts `seq` rnf liTables

-- | What we are in the middle of compiling. We keep a stack of these, to recognize a recursive call when we see
-- the name of a function whose definition is still being compiled. The body of a function is what the termination
-- checker inspects. An anonymous piece, i.e., an array given by a lambda or a quantified formula, is rendered
-- separately, and what it calls is not visible to the checker. So, a recursive call must not cross one.
data CompileFrame = CompilingFunction String -- ^ The body of the function with this name
                  | CompilingNested   String -- ^ An anonymous piece, with a description of what it is
                  deriving Eq

-- | The state of the symbolic interpreter
data State  = State { sbvContext            :: SBVContext
                    , pathCond              :: SVal                             -- ^ kind KBool
                    , stCfg                 :: SMTConfig
                    , stForCodeGen          :: !Bool             -- Also true in lambdas compiled for C.
                    , startTime             :: UTCTime
                    , rProgInfo             :: IORef ProgInfo
                    , runMode               :: IORef SBVRunMode
                    , rIncState             :: IORef IncState
                    , rCInfo                :: IORef [(String, CV)]
                    , rObservables          :: IORef (S.Seq (Name, CV -> Bool, SV))
                    , rctr                  :: IORef Int             -- Used for numbering SVs
                    , freshNameCtr          :: IORef Int             -- Used for calls to some
                    , rLambdaLevel          :: IORef (Maybe Int)     -- If Nothing, then top-level lambda
                    , rUsedKinds            :: IORef KindSet
                    , rUsedLbls             :: IORef (Set.Set String)
                    , rinps                 :: IORef Inputs
                    , rlambdaInps           :: IORef LambdaInputs
                    , rConstraints          :: IORef (S.Seq (Bool, [(String, String)], SV))
                    , rPartitionVars        :: IORef [String]
                    , routs                 :: IORef [SV]
                    , rtblMap               :: IORef TableMap
                    , spgm                  :: IORef SBVPgm
                    , rconstMap             :: IORef CnstMap
                    , rexprMap              :: IORef ExprMap
                    , rUIMap                :: IORef UIMap
                    , rUserFuncs            :: IORef (Map.Map String (VerifiedClosures, Maybe Int, SMTConfig -> IO SMTDef)) -- Function name to (verified closures, lambda level at first compilation, canonical compilation)
                    , rNameRoles            :: IORef (Map.Map String NameRole) -- What each user given name stands for. See 'claimName'.
                    , rRelations            :: IORef (Map.Map String SV)       -- Special relations, by internal name, with the node defining them
                    , rInfiniteCases        :: IORef [(String, SVal)]          -- Values that would be infinite if the condition holds, with a description
                    , rCompilingFuncs       :: IORef [CompileFrame]       -- What we are in the middle of compiling, innermost first. See 'CompileFrame'.
                    , rCgMap                :: IORef CgMap
                    , rDefns                :: IORef (Map.Map String (SMTDef, SBVType))
                    , rMeasureChecks        :: IORef [(String, Bool, SMTConfig -> IO ())]  -- Measure checks for recursive functions. Bool is True for productive (guarded), False for terminating.
                    , rFuncLambdaInfos      :: IORef (Map.Map String (LambdaInfo, Maybe Dynamic))
                      -- Body and optional (MeasureEval, [MeasureHelper]) for mutual recursion. Both types depend on this module.
                    , rSkipMeasureChecks    :: IORef Bool                                   -- If True, skip measure checking (used by TP and checker itself)
                    , rNoTermCheckFunctions :: IORef (Map.Map String Unchecked)            -- Functions that we take on faith: Those defined with smtFunctionNoTermination, and productive ones
                    , rSMTOptions           :: IORef [SMTOption]
                    , rOptGoals             :: IORef [Objective (SV, SV)]
                    , rAsserts              :: IORef [(String, Maybe CallStack, SV)]
                    , rModelState           :: IORef ModelState
                    , rSVCache              :: SVCache
                    , rQueryState           :: IORef (Maybe QueryState)
                    , parentState           :: Maybe State  -- Pointer to our parent if we're in a sublevel
                    }

-- | Chase to the root state. No infinite chains!
getRootState :: State -> State
getRootState st = maybe st getRootState (parentState st)

-- NFData is a bit of a lie, but it's sufficient, most of the content is iorefs that we don't want to touch
instance NFData State where
   rnf State{} = ()

-- | Get the current path condition
getSValPathCondition :: State -> SVal
getSValPathCondition = pathCond

-- | Extend the path condition with the given test value.
extendSValPathCondition :: State -> (SVal -> SVal) -> State
extendSValPathCondition st f = st{pathCond = f (pathCond st)}

-- | Are we running in proof mode?
inSMTMode :: State -> IO Bool
inSMTMode State{runMode} = do rm <- readIORef runMode
                              pure $ case rm of
                                       CodeGen     -> False
                                       LambdaGen{} -> False
                                       Concrete{}  -> False
                                       SMTMode{}   -> True

-- | The "Symbolic" value. Either a constant (@Left@) or a symbolic
-- value (@Right Cached@). Note that caching is essential for making
-- sure sharing is preserved.
data SVal = SVal !Kind !(Either CV (Cached SV))

-- | Kind instance for SVal simply passes the kind out
instance HasKind SVal where
  kindOf (SVal k _) = k

-- Show instance for t'SVal'. Not particularly "desirable", but will do if needed
-- NB. We do not show the type info on constant KBool values, since there's no
-- implicit "fromBoolean" applied to Booleans in Haskell; and thus a statement
-- of the form "True :: SBool" is just meaningless. (There should be a fromBoolean!)
instance Show SVal where
  show (SVal KBool (Left c))  = showCV False c
  show (SVal k     (Left c))  = showCV False c ++ " :: " ++ show k
  show (SVal k     (Right _)) =         "<symbolic> :: " ++ show k

-- | Things we do not support in interactive mode, at least for now!
noInteractive :: [String] -> a
noInteractive ss = error $ unlines $  ""
                                   :  "*** Data.SBV: Unsupported interactive/query mode feature."
                                   :  map ("***  " ++) ss
                                   ++ ["*** Data.SBV: Please report this as a feature request!"]

-- | Things we do not support in interactive mode, nor we ever intend to
noInteractiveEver :: [String] -> a
noInteractiveEver ss = error $ unlines $  ""
                                       :  "*** Data.SBV: Unsupported interactive/query mode feature."
                                       :  map ("***  " ++) ss

-- | Modification of the state, but carefully handling the interactive tasks.
-- Note that the state is always updated regardless of the mode, but we get
-- to also perform extra operation in interactive mode. (Typically error out, but also simply
-- ignore if it has no impact.)
modifyState :: State -> (State -> IORef a) -> (a -> a) -> IO () -> IO ()
modifyState st@State{runMode} field update interactiveUpdate = do
        R.modifyIORef' (field st) update
        rm <- readIORef runMode
        case rm of
          SMTMode _ IRun _ _ -> interactiveUpdate
          _                  -> pure ()

-- | Modify the incremental state
modifyIncState  :: State -> (IncState -> IORef a) -> (a -> a) -> IO ()
modifyIncState State{rIncState} field update = do
        incState <- readIORef rIncState
        R.modifyIORef' (field incState) update

-- | Add an observable
recordObservable :: State -> Text -> (CV -> Bool) -> SV -> IO ()
recordObservable st nm chk sv = modifyState st rObservables (S.|> (nm, chk, sv)) (pure ())

-- | Increment the variable counter
incrementInternalCounter :: State -> IO Int
incrementInternalCounter st = do ctr <- readIORef (rctr st)
                                 modifyState st rctr (+1) (pure ())
                                 pure ctr
{-# INLINE incrementInternalCounter #-}

-- | Increment the fresh-var counter
incrementFreshNameCounter :: State -> IO Int
incrementFreshNameCounter st = do ctr <- readIORef (freshNameCtr st)
                                  modifyState st freshNameCtr (+1) (pure ())
                                  pure ctr
{-# INLINE incrementFreshNameCounter #-}

-- | Kind of code we have for uninterpretation
data UICodeKind = UINone Bool     -- no code. If bool is true, then curried.
                | UISMT  SMTDef   -- SMTLib, first argument are the free-variables in it
                | UICgC  [String] -- Code-gen, currently only C

-- | The origin of an uninterpreted symbol determines its naming and C translation.
data UIName = UIGiven    String -- ^ Full name, given by the user. Cannot start with @sbvPrefix@.
            | UIInternal String -- ^ Full name, of something SBV itself defines. Must start with @sbvPrefix@.
            | UIFallback String String -- ^ Free value in SMT, with a diagnostic for generated C.
            | UIADT      ADTOp  -- ^ The name of an ADT operation based on the constructor

-- | Uninterpreted constants and functions. An uninterpreted constant is
-- a value that is indexed by its name. The only property the prover assumes
-- about these values are that they are equivalent to themselves; i.e., (for
-- functions) they return the same results when applied to same arguments.
-- We support uninterpreted-functions as a general means of black-box'ing
-- operations that are /irrelevant/ for the purposes of the proof; i.e., when
-- the proofs can be performed without any knowledge about the function itself.
svUninterpreted :: Kind -> UIName -> UICodeKind -> [SVal] -> SVal
svUninterpreted k nm code args = svUninterpretedGen k nm code args Nothing

svUninterpretedNamedArgs :: Kind -> UIName -> UICodeKind -> [(SVal, String)] -> SVal
svUninterpretedNamedArgs k nm code args = svUninterpretedGen k nm code (map fst args) (Just (map snd args))

svUninterpretedGen :: Kind -> UIName -> UICodeKind -> [SVal] -> Maybe [String] -> SVal
svUninterpretedGen k nm code args mbArgNames = SVal k $ Right $ cache result
  where result st = do let ty = SBVType (map kindOf args ++ [k])
                       op <- newUninterpreted st nm mbArgNames ty code
                       sws <- mapM (svToSV st) args
                       mapM_ forceSVArg sws
                       newExpr st k $ SBVApp op sws

-- | Create a new value, possibly with user given code. This function might change
-- the name given, putting bars around it if needed. That's the name returned.
newUninterpreted :: State -> UIName -> Maybe [String] -> SBVType -> UICodeKind -> IO Op
newUninterpreted st uiName mbArgNames t uiCode = do

  let rootState = getRootState st

      (adtOp, candName) = case uiName of
                            UIGiven    n   -> (False, n)
                            UIInternal n   -> (False, n)
                            UIFallback n _ -> (False, n)
                            UIADT      o   -> case o of
                                           ADTConstructor n _ -> (True, T.unpack n)
                                           ADTTester      n _ -> (True, T.unpack n)
                                           ADTAccessor    n _ _ -> (True, T.unpack n)

  -- determine the final name. We leave constructors alone.
  let nm = case () of
             () | adtOp                                   -> candName        -- ADT names go thru
                | True                                    -> barify candName -- surround with bars if not legitimate in SMTLib

      extraComment | nm == candName = ""
                   | otherwise      = " (Given: " ++ candName ++ ")"

      checkInternal n = unless (hasSBVPrefix n) $
        error $ unlines [ ""
                        , "*** Data.SBV: Impossible happened: Internal name " ++ show n ++ " does not start with " ++ show sbvPrefix ++ "."
                        , "*** Please report this as a bug."
                        ]

  -- The names SBV uses and the names users pick must be kept apart:
  case uiName of
    UIGiven n      -> when (hasSBVPrefix n) $
      error $ unlines [ ""
                      , "*** Data.SBV: User given name " ++ show n ++ " starts with " ++ show sbvPrefix ++ "."
                      , "***"
                      , "*** Names starting with " ++ show sbvPrefix ++ " are reserved for the functions and values SBV itself defines."
                      , "*** Please use a different name to avoid collisions."
                      ]
    UIInternal n   -> checkInternal n
    UIFallback n _ -> checkInternal n
    UIADT{}        -> pure ()

  -- Generated constructors have their own namespace checks. Only user
  -- declarations can shadow theory symbols here.
  let shadowsTheory = case uiName of
                        UIGiven{}    -> not (stForCodeGen st) && isTheorySymbol nm
                        UIInternal{} -> False
                        UIFallback{} -> False
                        UIADT{}      -> False
  when (isReserved nm || shadowsTheory) $
      error $ unlines [ ""
                      , "*** Data.SBV: User given name " ++ show nm ++ " is a reserved name in SMTLib."
                      , "***"
                      , "*** Please use a different name to avoid collisions."
                      ]

  -- Check if it looks like a name SBV generates:
  when (isSBVInternalName nm) $
      error $ unlines [ ""
                      , "*** Data.SBV: User given name " ++ show candName ++ " is of the form SBV uses for the variables it generates."
                      , "***"
                      , "*** Names of the form sN, lN_sN, and argsN (where N is a number) are reserved for internal use."
                      , "*** Please use a different name to avoid collisions."
                      ]

  isCurried <- case uiCode of
                 UINone c -> pure c
                 UISMT d  -> do -- Check for conflicting definitions with the same name
                                defs <- readIORef (rDefns st)
                                case Map.lookup nm defs of
                                  Just (oldDef, _)
                                    | not (smtDefEq d oldDef)
                                    -> conflictError nm
                                  Just{}  -> pure ()
                                  Nothing -> modifyState rootState rDefns (Map.insert nm (d, t))
                                               $ modifyIncState rootState rNewDefns (Map.insert nm (d, t))
                                pure True
                 UICgC c  -> -- No need to record the code in interactive mode: CodeGen doesn't use interactive
                             do modifyState st rCgMap (Map.insert nm c) (pure ())
                                pure True

  let checkType :: SBVType -> r -> r
      checkType t' cont
        | t /= t' = error $  "Uninterpreted constant " ++ show nm ++ extraComment ++ " used at incompatible types\n"
                          ++ "      Current type      : " ++ show t ++ "\n"
                          ++ "      Previously used at: " ++ show t'
        | True    = cont

  -- If we're not a constructor, register it:
  unless adtOp $ do
    uiMap <- readIORef (rUIMap st)
    case nm `Map.lookup` uiMap of
      Just (_, _, t') -> checkType t' (pure ())
      Nothing         -> modifyState rootState rUIMap (Map.insert nm (isCurried, mbArgNames, t))
                           $ modifyIncState rootState rNewUIs
                                              (\newUIs -> case nm `Map.lookup` newUIs of
                                                            Just (_, _, t') -> checkType t' newUIs
                                                            Nothing         -> Map.insert nm (isCurried, mbArgNames, t) newUIs)

  pure $ let tnm = T.pack nm
         in case uiName of
              UIGiven{}                  -> Uninterpreted tnm
              UIInternal{}               -> Uninterpreted tnm
              UIFallback _ reason
                | stForCodeGen st          -> CError tnm reason
                | True                     -> Uninterpreted tnm
              UIADT (ADTConstructor _ k) -> ADTOp (ADTConstructor tnm k)
              UIADT (ADTTester      _ k) -> ADTOp (ADTTester      tnm k)
              -- Keep call sites distinct in C, but never let them affect SMT sharing.
              UIADT (ADTAccessor _ k loc) -> ADTOp (ADTAccessor tnm k (if stForCodeGen st then loc else Nothing))

-- | Add a new sAssert based constraint
addAssertion :: State -> Maybe CallStack -> String -> SV -> IO ()
addAssertion st cs msg cond = do
    let assertion = (msg, cs, cond)
    modifyState st rAsserts (assertion:)
      $ noInteractive [ "Named assertions (sAssert):"
                      , "  Tag: " ++ msg
                      , "  Loc: " ++ maybe "Unknown" show cs
                      ]
    case rSVCache st of
      ValueCache{} -> pure ()
      CheckedCache _ checks -> addCheck checks (Assertion assertion)

-- | Create an internal variable, which acts as an input but isn't visible to the user.
-- Such variables are existentially quantified in a SAT context, and universally quantified
-- in a proof context.
newInternalVariable :: State -> Kind -> IO SV
newInternalVariable st k = do NamedSymVar sv nm <- newSV st k
                              let n = T.pack sbvHiddenPrefix <> nm
                                  v = NamedSymVar sv n
                              modifyState st rinps (addUserInput sv n) $ modifyIncState st rNewInps (v :)
                              pure sv
{-# INLINE newInternalVariable #-}

-- | Create a variable to be used in a constraint-expression
quantVar :: Quantifier -> State -> Kind -> IO SV
quantVar q st k = do v@(NamedSymVar sv _) <- newSV st k
                     modifyState st rlambdaInps (S.|> (q, v)) (pure ())
                     pure sv
{-# INLINE quantVar #-}

-- | Create a variable to be used in a lambda-expression
lambdaVar :: State -> Kind -> IO SV
lambdaVar = quantVar ALL
{-# INLINE lambdaVar #-}

-- | Create a new SV
newSV :: State -> Kind -> IO NamedSymVar
newSV st k = do ctr <- incrementInternalCounter st
                ll  <- readIORef (rLambdaLevel st)
                let sv = SV k (NodeId (sbvContext st, ll, ctr))
                when (ll == Just 0 && ctr >= 0) $ do
                   labels <- readIORef (rUsedLbls st)
                   unless (Set.null labels) $ do
                      let nm = show sv
                      when (Set.member nm labels) $ labelCollision nm
                registerKind st k
                pure $ NamedSymVar sv $ showText sv
{-# INLINE newSV #-}

-- | Register a new kind with the system, used for uninterpreted sorts.
-- NB: Is it safe to have new kinds in query mode? It could be that
-- the new kind might introduce a constraint that effects the logic. For
-- instance, if we're seeing 'Double' for the first time and using a BV
-- logic, then things would fall apart. But this should be rare, and hopefully
-- the success-response checking mechanism will catch the rare cases where this
-- is an issue. In either case, the user can always arrange for the right
-- logic by calling 'Data.SBV.setLogic' appropriately, so it seems safe to just
-- allow for this.
registerKind :: State -> Kind -> IO ()
registerKind st k = do
   let env = adtDefinitions k
       preds = validityInstances env k
   -- Check the declarations before resolving references by name.
   registerKindIn env st k k
   -- Sorts are registered once per name. Predicates are per concrete
   -- instance, including those first used in a lambda or a later query.
   unless (null env || Map.null preds) $
      R.modifyIORef' (rProgInfo (getRootState st)) $ \p -> p {progValidity = Map.union (progValidity p) preds}

-- Check each concrete root once, only if registration encounters an array.
-- rUsedKinds also includes phantom arguments and only keeps one instance
-- per ADT name, so it cannot tell us which roots have already been checked.
-- Defer any error to SMT emission to preserve concrete evaluation and C generation.
checkArrayIndices :: Kind -> ProgInfo -> ProgInfo
checkArrayIndices root p
  | Right checked <- progArrayChecks p, root `Set.notMember` checked
  = p {progArrayChecks = if containsRestrictedIndexArray root
                         then Left root
                         else Right $! Set.insert root checked}
  | True = p

-- | Retain the enclosing declarations while registering fields containing ADT references.
registerKindIn :: [Kind] -> State -> Kind -> Kind -> IO ()
registerKindIn env st root k
  | KADT sortName _ _ <- k, not (isRoundingMode k), isReserved sortName || sortName == "Unicode"
  = error $ "SBV: " ++ show sortName ++ " is a reserved sort; please use a different name."
  | True
  = do -- Adding a kind to the incState is tricky; we only need to add it
       --     *    If it's an uninterpreted sort that's not already in the general state
       --     * OR If it's a tuple-sort whose cardinality isn't already in the general state
       --     * OR If it's a list that's not already in the general state (so we can send the flatten commands)
       --     * OR If rationals are first used, so we can declare their datatype and equality helpers

       let rootState = getRootState st

       existingKinds <- readIORef (rUsedKinds rootState)

       unless (registeredADT existingKinds k) $
          modifyState rootState rUsedKinds (Set.insert k) $ do

              -- Why do we discriminate here? Because the incremental context is sensitive to the
              -- order: In particular, if an uninterpreted kind is already in there, we don't
              -- want to re-add because double-declaration would be wrong. See 'cvtInc' for details.
              let needsAdding = case k of
                                  KADT{}      -> True  -- Already checked above.
                                  KList{}     -> k `Set.notMember` existingKinds
                                  KRational   -> k `Set.notMember` existingKinds
                                  KTuple nks  -> not $ any (\case KTuple oks -> length nks == length oks; _ -> False) existingKinds
                                  _           -> False

              when needsAdding $ modifyIncState rootState rNewKinds (Set.insert k)

       -- Don't forget to register subkinds!
       case k of
         KVar      {}    -> pure ()
         KBool     {}    -> pure ()
         KBounded  {}    -> pure ()
         KUnbounded{}    -> pure ()
         KReal     {}    -> pure ()
         KFloat    {}    -> pure ()
         KDouble   {}    -> pure ()
         KFP       {}    -> pure ()
         KRational {}    -> pure ()
         KChar     {}    -> pure ()
         KString   {}    -> pure ()

         KApp _ ks       -> mapM_ register ks
         KADT _ pks cks  -> mapM_ register (map snd pks ++ concatMap snd cks ++ adtKindDependencies k)
         KList     ek    -> register ek
         KSet      ek
           | containsFloatsIn env ek && not (isSomeKindOfFloat ek)
           -> error $ unlines [ ""
                              , "*** Data.SBV: Unsupported: A set whose elements have floats inside them: " ++ show k
                              , "***"
                              , "*** Sets follow Data.Set for floats: The two zeros are the same element, and NaN is"
                              , "*** never an element. SBV supports this for sets of floats, but not if the floats"
                              , "*** are inside the elements, as in a set of tuples or of a data type with a float in it."
                              , "***"
                              , "*** Please report this as a feature request."
                              ]
           | True
           -> register ek
         KTuple    eks   -> mapM_ register eks
         KArray    k1 k2 -> do R.modifyIORef' (rProgInfo rootState) (checkArrayIndices root)
                               mapM_ register [k1, k2]
  where register = registerKindIn env st root

-- One SMT declaration covers all applications of the same type. Compare
-- the formal parameters and fields, never the actual arguments.
registeredADT :: KindSet -> Kind -> Bool
registeredADT kinds k@(KADT s ps cs) = any matches kinds
  where matches old@(KADT t qs ds)
          | s /= t                       = False
          | adtOrigin k == adtOrigin old
          , map fst ps == map fst qs
          , cs == ds                     = True
          | True                         = error $ unlines $
                 [ ""
                 , "*** Data.SBV: SMT sort " ++ show s ++ " has conflicting definitions."
                 ]
              ++ [ "***   " ++ src | Just src <- [adtOrigin old, adtOrigin k] ]
              ++ [ "*** Please use distinct type names. SMT sort names omit module qualifiers." ]
        matches _ = False
registeredADT _ _                    = False

-- Cache hits bypass newSV. Kind equality ignores registration metadata, so
-- the same literal or expression can hide a different Haskell declaration.
reuseSV :: State -> Kind -> SV -> IO SV
reuseSV st k sv = do
   ready <- kindRegistered st k
   unless ready $ registerKind st k
   pure sv

kindRegistered :: State -> Kind -> IO Bool
kindRegistered st k
  | hasADT k = do kinds <- readIORef (rUsedKinds (getRootState st))
                  pure $ all (registeredADT kinds) (adtDefinitions k)
  | True     = pure True
  where hasADT KADT{}       = True
        hasADT (KList e)    = hasADT e
        hasADT (KSet e)     = hasADT e
        hasADT (KArray i e) = hasADT i || hasADT e
        hasADT (KTuple ts)  = any hasADT ts
        hasADT (KApp _ ts)  = any hasADT ts
        hasADT _            = False

-- | Register a new label with the system, making sure they are unique and have no '|'s in them
registerLabel :: String -> State -> String -> IO ()
registerLabel whence st nm
  | isReserved nm
  = err "is a reserved string; please use a different name."
  | hasSBVPrefix nm
  = err $ "starts with " ++ show sbvPrefix ++ ", which is reserved for SBV; please use a different name."
  | '|' `elem` nm
  = err "contains the character `|', which is not allowed!"
  | '\\' `elem` nm
  = err "contains the character `\\', which is not allowed!"
  | True
  = do old <- readIORef $ rUsedLbls st
       if nm `Set.member` old
          then err "is used multiple times. Please do not use duplicate names!"
          else do checkNode nm
                  modifyState st rUsedLbls (Set.insert nm) (pure ())

  where err w = error $ "SBV (" ++ whence ++ "): " ++ show nm ++ " " ++ w

        -- Only inspect existing nodes for labels of the form sN. The counter
        -- alone is insufficient, since assumption proxies also consume IDs.
        -- 'newSV' handles the opposite order, including later query inputs.
        checkNode ('s':ds) | not (null ds), all (`elem` ("0123456789" :: String)) ds = do
          let root = getRootState st
              same = (== nm) . show
          inputs <- readIORef (rinps root)
          consts <- readIORef (rconstMap root)
          pgm    <- readIORef (spgm root)
          when (any (same . getSV) (userInputs inputs) || any (same . getSV) (internInputs inputs)
                || any same consts || any (same . fst) (pgmAssignments pgm)) $ labelCollision nm
        checkNode _ = pure ()

labelCollision :: String -> IO ()
labelCollision nm = error $ "SBV (Constraint): " ++ show nm ++ " conflicts with an internal node. Please use a different name."

-- | Create a new constant; hash-cons as necessary
newConst :: State -> CV -> IO SV
newConst st c = do
  constMap <- readIORef (rconstMap st)
  case c `Map.lookup` constMap of
    -- NB. Unlike in 'newExpr', we don't have to make sure the returned sv
    -- has the kind we asked for, because the constMap stores the full CV
    -- which already has a kind field in it.
    Just sv -> reuseSV st (kindOf c) sv
    Nothing -> do (NamedSymVar sv _) <- newSV st (kindOf c)
                  let ins = Map.insert c sv
                  modifyState st rconstMap ins $ modifyIncState st rNewConsts ins
                  pure sv
{-# INLINE newConst #-}

-- | Create a new table; hash-cons as necessary
getTableIndex :: State -> Kind -> Kind -> [SV] -> IO Int
getTableIndex st at rt elts = do
  let key = (at, rt, elts)
  tblMap <- readIORef (rtblMap st)
  case key `Map.lookup` tblMap of
    Just i -> pure i
    _      -> do let i   = Map.size tblMap
                     upd = Map.insert key i
                 modifyState st rtblMap upd $ modifyIncState st rNewTbls upd
                 pure i

-- | Create a new expression; hash-cons as necessary
newExpr :: State -> Kind -> SBVExpr -> IO SV
newExpr st k app = do
   let e = reorder (stForCodeGen st && k == KBool) app
   exprMap <- readIORef (rexprMap st)
   case e `Map.lookup` exprMap of
     -- NB. Check to make sure that the kind of the hash-consed value
     -- is the same kind as we're requesting. This might look unnecessary,
     -- at first, but `svSign` and `svUnsign` rely on this as we can
     -- get the same expression but at a different type. See
     -- <http://github.com/GaloisInc/cryptol/issues/566> as an example.
     Just sv | kindOf sv == k -> reuseSV st k sv
     _                        -> do (NamedSymVar sv _) <- newSV st k
                                    checkConsistent sv e
                                    let append (SBVPgm xs) = SBVPgm (xs S.|> (sv, e))
                                    modifyState st spgm append $ modifyIncState st rNewAsgns append
                                    modifyState st rexprMap (Map.insert e sv) (pure ())
                                    pure sv
{-# INLINE newExpr #-}

-- | Also check expressions assembled directly from internal nodes.
checkConsistent :: SV -> SBVExpr -> IO ()
checkConsistent (SV _ (NodeId (ctx, _, _))) (SBVApp _ args) = mapM_ (checkContext ctx) args
{-# INLINE checkConsistent #-}

-- | Node numbers are local to a run. Only global values can be shared across runs.
checkContext :: SBVContext -> SV -> IO ()
checkContext ctx (SV _ (NodeId (other, _, _))) =
   unless (ctx `compatibleContext` other) $ contextMismatchError ctx other
{-# INLINE checkContext #-}

-- | Are these compatible contexts? Either the same, or one of them is global
compatibleContext :: SBVContext -> SBVContext -> Bool
compatibleContext c1 c2 = c1 == c2 || c1 == globalSBVContext || c2 == globalSBVContext
{-# INLINE compatibleContext #-}

-- | Convert a symbolic value to an internal SV
svToSV :: State -> SVal -> IO SV
svToSV st (SVal _ (Left c))  = newConst st c
svToSV st (SVal _ (Right f)) = uncache f st

-- | Generalization of 'Data.SBV.svToSymSV'
svToSymSV :: MonadSymbolic m => SVal -> m SV
svToSymSV sbv = do st <- symbolicEnv
                   liftIO $ svToSV st sbv

-------------------------------------------------------------------------
-- * Symbolic Computations
-------------------------------------------------------------------------
-- | A Symbolic computation. Represented by a reader monad carrying the
-- state of the computation, layered on top of IO for creating unique
-- references to hold onto intermediate results.

-- | Computations which support symbolic operations
class MonadIO m => MonadSymbolic m where
  symbolicEnv :: m State

  default symbolicEnv :: (MonadTrans t, MonadSymbolic m', m ~ t m') => m State
  symbolicEnv = lift symbolicEnv

instance MonadSymbolic m             => MonadSymbolic (ExceptT e m)
instance MonadSymbolic m             => MonadSymbolic (MaybeT m)
instance MonadSymbolic m             => MonadSymbolic (ReaderT r m)
instance MonadSymbolic m             => MonadSymbolic (SS.StateT s m)
instance MonadSymbolic m             => MonadSymbolic (LS.StateT s m)
instance (MonadSymbolic m, Monoid w) => MonadSymbolic (SW.WriterT w m)
instance (MonadSymbolic m, Monoid w) => MonadSymbolic (LW.WriterT w m)

-- | A generalization of 'Data.SBV.Symbolic'.
newtype SymbolicT m a = SymbolicT { runSymbolicT :: ReaderT State m a }
                   deriving newtype ( Applicative, Functor, Monad, MonadIO, MonadTrans
                            , MonadError e, MonadState s, MonadWriter w
                            , MonadFail
                            )

-- | `MonadSymbolic` instance for `SymbolicT m`
instance MonadIO m => MonadSymbolic (SymbolicT m) where
  symbolicEnv = SymbolicT ask

-- | Map a computation over the symbolic transformer.
mapSymbolicT :: (ReaderT State m a -> ReaderT State n b) -> SymbolicT m a -> SymbolicT n b
mapSymbolicT f = SymbolicT . f . runSymbolicT
{-# INLINE mapSymbolicT #-}

-- Have to define this one by hand, because we use ReaderT in the implementation
instance MonadReader r m => MonadReader r (SymbolicT m) where
  ask = lift ask
  local f = mapSymbolicT $ mapReaderT $ local f

-- | 'Symbolic' is specialization of t'SymbolicT' to the `IO` monad. Unless you are using
-- transformers explicitly, this is the type you should prefer.
type Symbolic = SymbolicT IO

-- | Create a symbolic value, based on the quantifier we have. If an
-- explicit quantifier is given, we just use that. If not, then we
-- pick the quantifier appropriately based on the run-mode.
-- @randomCV@ is used for generating random values for this variable
-- when used for @quickCheck@ or 'Data.SBV.Tools.GenTest.genTest' purposes.
svMkSymVar :: VarContext -> Kind -> Maybe String -> State -> IO SVal
svMkSymVar = svMkSymVarGen False

-- | Create an existentially quantified tracker variable
svMkTrackerVar :: Kind -> String -> State -> IO SVal
svMkTrackerVar k nm = svMkSymVarGen True (NonQueryVar (Just EX)) k (Just nm)

-- | Generalization of 'Data.SBV.sWordN'
sWordN :: MonadSymbolic m => Int -> String -> m SVal
sWordN w nm = symbolicEnv >>= liftIO . svMkSymVar (NonQueryVar Nothing) (KBounded False w) (Just nm)

-- | Generalization of 'Data.SBV.sWordN_'
sWordN_ :: MonadSymbolic m => Int -> m SVal
sWordN_ w = symbolicEnv >>= liftIO . svMkSymVar (NonQueryVar Nothing) (KBounded False w) Nothing

-- | Generalization of 'Data.SBV.sIntN'
sIntN :: MonadSymbolic m => Int -> String -> m SVal
sIntN w nm = symbolicEnv >>= liftIO . svMkSymVar (NonQueryVar Nothing) (KBounded True w) (Just nm)

-- | Generalization of 'Data.SBV.sIntN_'
sIntN_ :: MonadSymbolic m => Int -> m SVal
sIntN_ w = symbolicEnv >>= liftIO . svMkSymVar (NonQueryVar Nothing) (KBounded True w) Nothing

-- | Create a symbolic value, based on the quantifier we have. If an
-- explicit quantifier is given, we just use that. If not, then we
-- pick the quantifier appropriately based on the run-mode.
-- @randomCV@ is used for generating random values for this variable
-- when used for @quickCheck@ or 'Data.SBV.Tools.GenTest.genTest' purposes.
svMkSymVarGen :: Bool -> VarContext -> Kind -> Maybe String -> State -> IO SVal
svMkSymVarGen isTracker varContext k mbNm st = do
        registerKind st k

        rm <- readIORef (runMode st)

        let varInfo = case mbNm of
                        Nothing -> "While defining a variable of type " ++ show k
                        Just nm -> "While defining: " ++ nm ++ " :: " ++ show k

            disallow what  = error $ unlines [ "*** Data.SBV: Unsupported: " ++ what
                                             , "***"
                                             , "*** " ++ varInfo
                                             , "*** "
                                             , "*** In mode: " ++ show rm
                                             ]

            (isQueryVar, mbQ) = case varContext of
                                  NonQueryVar mq -> (False, mq)
                                  QueryVar       -> (True,  Just EX)

            mkS q = do (NamedSymVar sv internalName) <- newSV st k
                       let nm = maybe internalName T.pack mbNm
                       introduceUserName st (isQueryVar, isTracker) nm k q sv

            mkC cv = do modifyState st rCInfo ((fromMaybe "_" mbNm, cv):) (pure ())
                        pure $ SVal k (Left cv)

        case (mbQ, rm) of
          (Just q,  SMTMode{}          ) -> mkS q
          (Nothing, SMTMode _ _ isSAT _) -> mkS (if isSAT then EX else ALL)

          (Just EX, CodeGen{})           -> disallow "Existentially quantified variables"
          (_      , CodeGen)             -> mkS ALL  -- code generation, pick universal

          (Just EX, Concrete Nothing)    -> disallow "Existentially quantified variables"
          (_      , Concrete Nothing)    -> randomCV k >>= mkC

          (Just EX, LambdaGen{})         -> disallow "Existentially quantified variables"
          (_,       LambdaGen{})         -> mkS ALL

          -- During validation the same inputs are declared in the same order,
          -- but constant folding changes node numbers (and anonymous names).
          -- Consume one binding per input. Internal witnesses, e.g. the bits
          -- of a float, can disappear entirely during concrete replay.
          (_      , Concrete (Just (isSat, env))) -> do
                -- Keep input slots in the numbering used by diagnostics.
                _ <- incrementInternalCounter st
                let internal (NamedSymVar _ nm, _) = T.pack sbvHiddenPrefix `T.isPrefixOf` nm
                                                  && Just nm /= fmap T.pack mbNm
                    bad why = error $ unlines [ ""
                                              , "*** Data.SBV: Cannot validate the model. " ++ varInfo
                                              , "*** " ++ why
                                              , "*** To turn validation off, use `cfg{validateModel = False}`"
                                              ]
                -- Objective trackers follow the user inputs in the model. Their
                -- values are irrelevant when validating just the constraints.
                if isTracker
                   then mkC $ mkConstCV k (0 :: Integer)
                   else case dropWhile internal env of
                          [] -> bad "No input binding remains."
                          (nsv, cv) : rest
                            | kindOf cv /= k -> bad $ "Expected " ++ show k ++ ", got " ++ show (nsv, kindOf cv)
                            | True           -> do writeIORef (runMode st) $ Concrete (Just (isSat, rest))
                                                   mkC cv

-- | Introduce a new user name. We simply append a suffix if we have seen this variable before.
introduceUserName :: State -> (Bool, Bool) -> Text -> Kind -> Quantifier -> SV -> IO SVal
introduceUserName st@State{runMode} (isQueryVar, isTracker) nmOrig k q sv = do
        old <- allInputs <$> readIORef (rinps st)

        let nm  = mkUnique nmOrig old

        -- If this is not a query variable and we're in a query, reject it.
        -- See https://github.com/LeventErkok/sbv/issues/554 for the rationale.
        -- In theory, it should be possible to support this, but fixing it is
        -- rather costly as we'd have to track the regular updates and sync the
        -- incremental state appropriately. Instead, we issue an error message
        -- and ask the user to obey the query mode rules.
        rm <- readIORef runMode
        case rm of
          SMTMode _ IRun _ _ | not isQueryVar -> noInteractiveEver [ "Adding a new input variable in query mode: " ++ show nm
                                                                   , ""
                                                                   , "Hint: Use freshVar/freshVar_ for introducing new inputs in query mode."
                                                                   ]
          _                                   -> pure ()

        if isTracker && q == ALL
           then error $ "SBV: Impossible happened! A universally quantified tracker variable is being introduced: " ++ show nm
           else do let newInp olds = case q of
                                      EX  -> toNamedSV sv nm : olds
                                      ALL -> noInteractive [ "Adding a new universally quantified variable: "
                                                           , "  Name      : " ++ show nm
                                                           , "  Kind      : " ++ show k
                                                           , "  Quantifier: Universal"
                                                           , "  Node      : " ++ show sv
                                                           , "Only existential variables are supported in query mode."
                                                           ]
                   if isTracker
                      then modifyState st rinps (addInternInput sv nm)
                                     $ noInteractive ["Adding a new tracker variable in interactive mode: " ++ show nm]
                      else modifyState st rinps (addUserInput sv nm)
                                     $ modifyIncState st rNewInps newInp
                   -- Even an unconstrained input is declared. Make it available to
                   -- getValue's lookup-only path on its very first read.
                   let v = cache (const (pure sv))
                   case rm of
                     SMTMode QueryExternal    _ _ _ -> void (uncache v st)
                     SMTMode QueryInternal    _ _ _ -> pure ()
                     SMTMode QuerySingleCheck _ _ _ -> pure ()
                     LambdaGen{}                    -> pure ()
                     CodeGen                        -> pure ()
                     Concrete{}                     -> pure ()
                   pure $ SVal k (Right v)

   where -- The following can be rather slow if we keep reusing the same prefix, but I doubt it'll be a problem in practice
         -- Also, the following will fail if we span the range of integers without finding a match, but your computer would
         -- die way ahead of that happening if that's the case!
         mkUnique :: T.Text -> Set.Set Name -> T.Text
         mkUnique prefix names = case dropWhile (`Set.member` names) (prefix : [prefix <> "_" <> showText i | i <- [(0::Int)..]]) of
                                   h:_ -> h
                                   _   -> error $ "mkUnique: Impossible happened! Couldn't get a unique name for " ++ show (prefix, names)

-- | Create a new state
mkNewState :: MonadIO m => SMTConfig -> SBVRunMode -> m State
mkNewState cfg currentRunMode = liftIO $ do
     currTime           <- getCurrentTime
     progInfo           <- newIORef ProgInfo { hasQuants         = False
                                             , progSpecialRels   = []
                                             , progTransClosures = []
                                             , progArrayChecks   = Right Set.empty
                                             , progValidity      = Map.empty
                                             , progDefinitions   = []
                                             , progAssertGroups  = []
                                             }
     rm                 <- newIORef currentRunMode
     ctr                <- newIORef (-2) -- start from -2; False and True will always occupy the first two elements
     fnctr              <- newIORef 0
     lambda             <- newIORef $ case currentRunMode of
                                        SMTMode{}     -> Just 0
                                        CodeGen{}     -> Just 0
                                        Concrete{}    -> Just 0
                                        LambdaGen mbi -> mbi
     cInfo              <- newIORef []
     observes           <- newIORef mempty
     pgm                <- newIORef (SBVPgm S.empty)
     emap               <- newIORef Map.empty
     cmap               <- newIORef Map.empty
     inps               <- newIORef mempty
     lambdaInps         <- newIORef mempty
     outs               <- newIORef []
     tables             <- newIORef Map.empty
     userFuncs          <- newIORef Map.empty
     compilingFuncs     <- newIORef []
     nameRoles          <- newIORef Map.empty
     relations          <- newIORef Map.empty
     infiniteCases      <- newIORef []
     uis                <- newIORef Map.empty
     cgs                <- newIORef Map.empty
     defns              <- newIORef Map.empty
     measureChecks      <- newIORef []
     funcLambdaInfos    <- newIORef Map.empty
     skipMeasureChecks  <- newIORef False
     noTermCheckFuncs   <- newIORef Map.empty
     let checkedCache = CheckedCache <$> newIORef IMap.empty <*> (Checks <$> newIORef ISet.empty <*> newIORef S.empty <*> newIORef [])
     swCache            <- case currentRunMode of
                             SMTMode _ ISafe _ _ -> checkedCache
                             CodeGen             -> checkedCache
                             _                   -> ValueCache <$> newIORef IMap.empty
     usedKinds          <- newIORef Set.empty
     usedLbls           <- newIORef Set.empty
     cstrs              <- newIORef S.empty
     pvs                <- newIORef []
     smtOpts            <- newIORef []
     optGoals           <- newIORef []
     asserts            <- newIORef []
     modelState         <- newIORef NeedsCheck
     istate             <- newIORef =<< newIncState
     qstate             <- newIORef Nothing
     ctx                <- genSBVContext
     pure $ State { sbvContext            = ctx
                  , runMode               = rm
                  , stCfg                 = cfg
                  , stForCodeGen          = case currentRunMode of
                                              SMTMode{}   -> False
                                              CodeGen     -> True
                                              LambdaGen{} -> False
                                              Concrete{}  -> False
                  , startTime             = currTime
                  , rProgInfo             = progInfo
                  , pathCond              = SVal KBool (Left trueCV)
                  , rIncState             = istate
                  , rCInfo                = cInfo
                  , rObservables          = observes
                  , rctr                  = ctr
                  , freshNameCtr          = fnctr
                  , rLambdaLevel          = lambda
                  , rUsedKinds            = usedKinds
                  , rUsedLbls             = usedLbls
                  , rinps                 = inps
                  , rlambdaInps           = lambdaInps
                  , routs                 = outs
                  , rtblMap               = tables
                  , spgm                  = pgm
                  , rconstMap             = cmap
                  , rexprMap              = emap
                  , rUserFuncs            = userFuncs
                  , rNameRoles            = nameRoles
                  , rRelations            = relations
                  , rInfiniteCases        = infiniteCases
                  , rCompilingFuncs       = compilingFuncs
                  , rUIMap                = uis
                  , rCgMap                = cgs
                  , rDefns                = defns
                  , rMeasureChecks        = measureChecks
                  , rFuncLambdaInfos      = funcLambdaInfos
                  , rSkipMeasureChecks    = skipMeasureChecks
                  , rNoTermCheckFunctions = noTermCheckFuncs
                  , rSVCache              = swCache
                  , rConstraints          = cstrs
                  , rPartitionVars        = pvs
                  , rSMTOptions           = smtOpts
                  , rOptGoals             = optGoals
                  , rAsserts              = asserts
                  , rModelState           = modelState
                  , rQueryState           = qstate
                  , parentState           = Nothing
                  }

-- | Generalization of 'Data.SBV.runSymbolic'
runSymbolic :: MonadIO m => SMTConfig -> SBVRunMode -> SymbolicT m a -> m (a, Result)
runSymbolic cfg currentRunMode comp = do
   -- Verbose diagnostics can start before the solver is launched. Keep
   -- them separate from the replayable SMT-LIB stream from the outset.
   case (verbose cfg, redirectVerbose cfg, transcript cfg) of
     (True, Just logFile, Just traceFile) -> do
       same <- liftIO $ equalFilePath <$> canonicalizePath logFile <*> canonicalizePath traceFile
       when same $ error $ "Data.SBV: redirectVerbose and transcript must use different files. Both refer to " ++ show traceFile
     _ -> pure ()
   st <- mkNewState cfg currentRunMode
   runSymbolicInState st comp

-- | Catch the catastrophic case of context mismatch
-- NB. We're not printing _ctx1/_ctx2 here (hence the underscored variables).
-- The reason is that they can get different values; causing test-suite failures with no helpful info.
contextMismatchError :: SBVContext -> SBVContext -> a
contextMismatchError _ctx1 _ctx2 = error $ unlines [
                               "Data.SBV: Mismatched contexts detected."
                             , "***"
                             , "*** This happens if you call a proof-function (prove/sat/runSMT/isSatisfiable) etc."
                             , "*** while another one is in execution, or use results from one such call in another."
                             , "*** Please avoid such nested calls, all interactions should be from the same context."
                             , "*** See https://github.com/LeventErkok/sbv/issues/71 for several examples."
                             ]

-- | Run a symbolic computation in a given state
runSymbolicInState :: MonadIO m => State -> SymbolicT m a -> m (a, Result)
runSymbolicInState st (SymbolicT c) = do
   _ <- liftIO $ newConst st falseCV -- s(-2) == falseSV
   _ <- liftIO $ newConst st trueCV  -- s(-1) == trueSV
   r <- runReaderT c st
   res <- liftIO $ extractSymbolicSimulationState st

   -- Check that the state wasn't clobbered in any way
   let check ctx | ctx == sbvContext st || ctx == globalSBVContext
                 = pure ()
                 | True
                 = contextMismatchError (sbvContext st) ctx

   mapM_ check $ nubOrd $ G.universeBi res

   pure (r, res)

-- | Grab the program from a running symbolic simulation state.
extractSymbolicSimulationState :: State -> IO Result
extractSymbolicSimulationState st@State{ runMode=rrm
                                       , spgm=pgm, rinps=inps, rlambdaInps=linps, routs=outs, rtblMap=tables
                                       , rUIMap=uis, rDefns=defns
                                       , rAsserts=asserts, rUsedKinds=usedKinds, rCgMap=cgs, rCInfo=cInfo, rConstraints=cstrs
                                       , rObservables=observes, rProgInfo=progInfo
                                       } = do
   rm <- readIORef rrm
   -- Finish the checks before taking the snapshot of assignments. safe
   -- reads the resulting checks in its query, after setup has ended.
   case (rm, rSVCache st) of
     (SMTMode _ IRun _ _, _) -> pure ()
     (_, CheckedCache _ cs)  -> resolveChecks st cs
     _                       -> pure ()

   SBVPgm rpgm <- readIORef pgm

   inpsO <- do Inputs{userInputs, internInputs} <- readIORef inps
               ls <- readIORef linps

               let lambdaOnly = case rm of
                                  SMTMode{}   -> False
                                  CodeGen{}   -> False
                                  Concrete{}  -> False
                                  LambdaGen{} -> True
                   topInps = (F.toList userInputs, F.toList internInputs)
                   lamInps = F.toList ls

               if lambdaOnly
                  then case topInps of
                          ([], []) -> pure $ ResultLamInps (F.toList ls)
                          (xs, ys) -> error $ unlines [ ""
                                                      , "*** Data.SBV: Impossible happened; saw inputs in lambda mode."
                                                      , "***"
                                                      , "***   Inps    : " ++ show xs
                                                      , "***   Trackers: " ++ show ys
                                                      ]
                  else case lamInps of
                          [] -> pure $ ResultTopInps topInps
                          _  -> error $ unlines [ ""
                                                , "*** Data.SBV: Impossible happened; saw lambda inputs in regular mode."
                                                , "***"
                                                , "***   Params: " ++ show lamInps
                                                ]

   outsO <- reverse <$> readIORef outs

   let arrange (i, (at, rt, es)) = ((i, at, rt), es)

   constMap <- readIORef (rconstMap st)
   let cnsts = mapToSortedList constMap

   tbls  <- map arrange . mapToSortedList <$> readIORef tables
   defnMap <- readIORef defns
   let ds         = Map.toList defnMap
       definedSet = Map.keysSet defnMap
   unint <- do unints <- Map.toList <$> readIORef uis
               -- drop those that has a definition associated with it
               pure [ui | ui@(nm, _) <- unints, nm `Set.notMember` definedSet]
   knds  <- readIORef usedKinds
   cgMap <- Map.toList <$> readIORef cgs

   traceVals   <- reverse <$> readIORef cInfo
   observables <- fmap (\(n,f,sv) -> (T.unpack n, f, sv)) . F.toList <$> readIORef observes
   extraCstrs  <- readIORef cstrs
   assertions  <- reverse <$> readIORef asserts

   pinfo <- readIORef progInfo

   pure $ Result pinfo knds traceVals observables cgMap inpsO (constMap, cnsts) tbls unint ds (SBVPgm rpgm) extraCstrs assertions outsO

-- | Generalization of 'Data.SBV.addNewSMTOption'
addNewSMTOption :: MonadSymbolic m => SMTOption -> m ()
addNewSMTOption o = do st <- symbolicEnv
                       codeGeneration <- liftIO $ isCodeGenMode st
                       when codeGeneration $ error "SBV->C: SMT solver options have no executable C semantics; remove setOption from the code-generation program."
                       liftIO $ modifyState st rSMTOptions (o:) (pure ())

-- | Generalization of 'Data.SBV.imposeConstraint'
imposeConstraint :: MonadSymbolic m => Bool -> [(String, String)] -> SVal -> m ()
imposeConstraint isSoft attrs c = do st <- symbolicEnv
                                     liftIO $ do mapM_ (registerLabel "Constraint" st) [nm | (":named",  nm) <- attrs]
                                                 internalConstraint st isSoft attrs c

-- | Require a boolean condition that defines a value we created, as opposed to one the user asked for: The
-- relation a transitive closure is the closure of, what the value picked by @some@ satisfies, and the like. The
-- difference shows up in queries: The value survives when the assertion frame it was created in is popped, or
-- when the assertions are reset, so its definition has to be put back, while the constraints of the user go away.
-- We keep track of these for that purpose, see 'Data.SBV.Control.pop'.
definingConstraint :: State -> SVal -> IO ()
definingConstraint st b = do v <- svToSV st b

                             -- If we are in a sub-state (the body of a lambda, say), then the constraint is a part of
                             -- that body, and goes wherever it goes. Only the top-level ones need to be tracked.
                             unless (v == trueSV || isJust (parentState st)) $
                                R.modifyIORef' (rProgInfo st) $ \u -> if v `elem` progDefinitions u
                                                                                   then u
                                                                                   else u{progDefinitions = progDefinitions u ++ [v]}

                             internalConstraint st False [] b

-- | Require a boolean condition to be true in the state. Only used for internal purposes.
internalConstraint :: State -> Bool -> [(String, String)] -> SVal -> IO ()
internalConstraint st isSoft attrs b = do v <- svToSV st b

                                          rm <- liftIO $ readIORef (runMode st)

                                          -- Are we running validation? If so, we always want to
                                          -- add the constraint for debug purposes. Otherwise
                                          -- we only add it if it's interesting; i.e., not directly
                                          -- true or has some attributes.
                                          let isValidating = case rm of
                                                               SMTMode _ _ _ cfg -> validationRequested cfg
                                                               CodeGen           -> False
                                                               LambdaGen{}       -> False
                                                               Concrete Nothing  -> False
                                                               Concrete (Just _) -> True   -- The case when we *are* running the validation

                                          let c           = (isSoft, attrs, v)
                                              interesting = v /= trueSV || not (null attrs)

                                          when (isValidating || interesting) $ do
                                               when (stForCodeGen st) $ finishCheckGroup st
                                               modifyState st rConstraints (S.|> c)
                                                            $ modifyIncState st rNewConstraints (S.|> c)

-- | Generalization of 'Data.SBV.addSValOptGoal'
addSValOptGoal :: MonadSymbolic m => Objective SVal -> m ()
addSValOptGoal obj = do st <- symbolicEnv
                        mode <- liftIO $ readIORef (runMode st)
                        case mode of
                          CodeGen -> error "SBV->C: Optimization objectives require a solver and cannot be compiled to executable C."
                          _       -> pure ()

                        -- create the tracking variable here for the metric
                        let mkGoal nm orig = liftIO $ do origSV  <- svToSV st orig
                                                         track   <- svMkTrackerVar (kindOf orig) nm st
                                                         trackSV <- svToSV st track
                                                         pure (origSV, trackSV)

                        let walk (Minimize          nm v)     = Minimize nm                     <$> mkGoal nm v
                            walk (Maximize          nm v)     = Maximize nm                     <$> mkGoal nm v
                            walk (AssertWithPenalty nm v mbP) = flip (AssertWithPenalty nm) mbP <$> mkGoal nm v

                        !obj' <- walk obj
                        liftIO $ modifyState st rOptGoals (obj' :)
                                           $ noInteractive [ "Adding an optimization objective:"
                                                           , "  Objective: " ++ show obj
                                                           ]

-- | Generalization of 'Data.SBV.outputSVal'
outputSVal :: MonadSymbolic m => SVal -> m ()
outputSVal (SVal _ (Left c)) = do
  st <- symbolicEnv
  sv <- liftIO $ newConst st c
  liftIO $ modifyState st routs (sv:) (pure ())
outputSVal (SVal _ (Right f)) = do
  st <- symbolicEnv
  sv <- liftIO $ uncache f st
  liftIO $ modifyState st routs (sv:) (pure ())

---------------------------------------------------------------------------------
-- * Cached values
---------------------------------------------------------------------------------

-- | We implement a peculiar caching mechanism, applicable to the use case in
-- implementation of SBV's.  Whenever we do a state based computation, we do
-- not want to keep on evaluating it in the then-current state. That will
-- produce essentially a semantically equivalent value. Thus, we want to run
-- it only once, and reuse that result, capturing the sharing at the Haskell
-- level. This is similar to the "type-safe observable sharing" work, but also
-- takes into the account of how symbolic simulation executes.
--
-- See Andy Gill's type-safe observable sharing trick for the inspiration behind
-- this technique: <http://ku-fpg.github.io/files/Gill-09-TypeSafeReification.pdf>
--
-- Note that this is *not* a general memo utility!
newtype Cached a = Cached (State -> IO a)

-- | Cache a state-based computation
cache :: (State -> IO a) -> Cached a
cache = Cached

-- | Inspect the scope of a free variable without importing it into the current
-- cache. TP needs to diagnose an escaped induction hypothesis itself.
variableContext :: State -> SVal -> IO SBVContext
variableContext st (SVal _ (Right (Cached f))) = do SV _ (NodeId (ctx, _, _)) <- f st
                                                    pure ctx
variableContext _  (SVal _ (Left _))           = pure globalSBVContext

-- | Probe the root only. A miss must not evaluate the computation: getValue
-- needs to take its snapshot before any new nodes can be allocated.
lookupCachedSV :: State -> SVal -> IO (Maybe SV)
lookupCachedSV st (SVal _ (Right (Cached f))) =
    case rSVCache st of
      ValueCache rc     -> lookupCache rc f (pure . Just)       (const (pure Nothing))
      CheckedCache rc _ -> lookupCache rc f (pure . Just . fst) (const (pure Nothing))
lookupCachedSV st (SVal k (Left c)) = do
        hit <- Map.lookup c <$> readIORef (rconstMap st)
        case hit of
          Nothing -> pure Nothing
          Just{}  -> do ready <- kindRegistered st k
                        pure $ if ready then hit else Nothing

-- | Check ownership before caching a node. A query can send it straight to
-- the solver without building an expression or waiting for the final context
-- check in @runSymbolicInState@. Cache hits have already passed this check.
uncache :: Cached SV -> State -> IO SV
uncache (Cached f) st = case rSVCache st of
    ValueCache rc -> lookupCache rc f pure $ \insert -> do
        v <- f st
        checkContext (sbvContext st) v
        insert v
        pure v
    CheckedCache rc checks -> do
        -- A hit on a shared parent bypasses even the cache lookup for
        -- an sAssert inside it. Remember the whole subexpression's uses.
        (v, uses) <- lookupCache rc f pure $ \insert -> do
            entry <- collectChecks checks (f st)
            checkContext (sbvContext st) (fst entry)
            insert entry
            pure entry
        unless (ISet.null uses) $ R.modifyIORef' (currentChecks checks) (ISet.union uses)
        pure v

-- Accumulate only the direct dependencies of this computation.
collectChecks :: Checks -> IO SV -> IO (SV, ISet.IntSet)
collectChecks Checks{currentChecks} action =
    C.bracket (readIORef currentChecks) (writeIORef currentChecks) $ \_ -> do
        writeIORef currentChecks ISet.empty
        (,) <$> action <*> readIORef currentChecks

addCheck :: Checks -> Check -> IO ()
addCheck Checks{currentChecks, checkNodes} node = do
    nodes <- readIORef checkNodes
    writeIORef checkNodes $! nodes S.|> node
    R.modifyIORef' currentChecks (ISet.insert (S.length nodes))

-- A hard constraint in C can protect a subsequent check, or itself
-- depend on a checked value. Keep uses on opposite sides separate.
finishCheckGroup :: State -> IO ()
finishCheckGroup st = case rSVCache st of
    ValueCache{} -> pure ()
    CheckedCache _ Checks{currentChecks, beforeConstraints} -> do
      roots <- readIORef currentChecks
      unless (ISet.null roots) $ do
        !n <- S.length <$> readIORef (rConstraints st)
        R.modifyIORef' beforeConstraints ((n, roots):)
        writeIORef currentChecks ISet.empty

-- | Group the checks of each branch. In a chain of ites sharing an
-- accumulator, neither arm needs to copy all the earlier checks.
checkedBranches :: Checks -> State -> SV -> SVal -> SVal -> IO (SV, SV)
checkedBranches checks st test a b = do
    (swa, lhs) <- collectChecks checks (svToSV st a)
    (swb, rhs) <- collectChecks checks (svToSV st b)
    -- A check needed to compute the test is already unconditional here.
    required <- readIORef (currentChecks checks)
    let left  = ISet.difference lhs required
        right = ISet.difference rhs required
    unless (ISet.null left && ISet.null right) $
      addCheck checks (Branch test (ISet.intersection left right) (ISet.difference left right) (ISet.difference right left))
    pure (swa, swb)

resolveChecks :: State -> Checks -> IO ()
resolveChecks st Checks{currentChecks, checkNodes, beforeConstraints} = do
    nodes <- readIORef checkNodes
    unless (null nodes) $ do
      roots <- readIORef currentChecks
      if stForCodeGen st
        then do prior <- readIORef beforeConstraints
                n <- S.length <$> readIORef (rConstraints st)
                groups <- cCheckGroups st nodes (reverse ([(n, roots) | not (ISet.null roots)] ++ prior))
                R.modifyIORef' (rProgInfo st) $ \p -> p{progAssertGroups = groups}
        else safetyChecks st nodes roots

-- Work backwards from the outputs. By the time we reach a check, every
-- use has contributed its path. A check common to both arms inherits the
-- incoming path unchanged. Query each assertion once, in registration order.
safetyChecks :: State -> S.Seq Check -> ISet.IntSet -> IO ()
safetyChecks st nodes roots = do
    initial <- include IMap.empty trueSV roots
    checks <- visit initial []
    results <- mapM guardCheck checks
    writeIORef (rAsserts st) (reverse results)
  where visit paths acc = case IMap.maxViewWithKey paths of
          Nothing -> pure acc
          Just ((i, pc), rest) -> case S.index nodes i of
            Assertion assertion -> visit rest ((pc, assertion) : acc)
            Branch t common l r -> do
              both <- include rest pc common
              left <- branch both pc (pure t) l
              paths' <- branch left pc (newExpr st KBool (SBVApp Not [t])) r
              visit paths' acc

        branch paths pc test ids
          | ISet.null ids = pure paths
          | True          = do here <- test >>= guardBy pc
                               include paths here ids

        include paths pc ids = foldM add paths (ISet.toList ids)
          where add m i = case IMap.lookup i m of
                  Nothing -> pure $! IMap.insert i pc m
                  Just p | p == trueSV || p == pc -> pure m
                         | pc == trueSV           -> pure $! IMap.insert i pc m
                         | True -> do q <- newExpr st KBool (SBVApp Or [pc, p])
                                      pure $! IMap.insert i q m

        guardCheck (pc, (msg, cs, bad)) = do
          v <- guardBy pc bad
          pure (msg, cs, v)

        guardBy pc v | pc == trueSV = pure v
                     | True         = newExpr st KBool (SBVApp And [pc, v])

-- In C a later guard may use the very value we are checking. Build a
-- status for each node in dependency order instead of evaluating all
-- guards up front. Zero means success; other values index resAssertions
-- from one. An ordinary ite lets the C scheduler skip the remaining
-- checks (and any partial operations they need) after the first failure.
cCheckGroups :: State -> S.Seq Check -> [(Int, ISet.IntSet)] -> IO [(Int, SV)]
cCheckGroups st nodes groups = do
    zero <- status 0
    let first p q | p == zero = pure q
                  | q == zero = pure p
                  | True      = do ok <- newExpr st KBool (SBVApp (Equal False) [p, zero])
                                   choose ok q p

        run known ids = foldM first zero [S.index known i | i <- ISet.toList ids]

        build (known, !n) (Assertion (_, _, bad)) = do
          number <- status (n+1)
          failure <- choose bad number zero
          pure (known S.|> failure, n+1)
        build (known, n) (Branch t common l r) = do
          both  <- run known common
          left  <- run known l
          right <- run known r
          arm   <- choose t left right
          failure <- first both arm
          pure (known S.|> failure, n)

    (statuses, _) <- foldM build (S.empty, 0) nodes
    mapM (\(n, ids) -> (,) n <$> run statuses ids) groups
  where kind = KBounded False 64
        status :: Int -> IO SV
        status = newConst st . mkConstCV kind
        choose t a b | a == b = pure a
                     | True   = newExpr st kind (SBVApp Ite [t, a, b])

-- Share the stable-name lookup with the read-only probe.
lookupCache :: IORef (Cache a) -> (State -> IO SV) -> (a -> IO b) -> ((a -> IO ()) -> IO b) -> IO b
lookupCache rCache f hit miss = do
        stored <- readIORef rCache
        sn <- f `seq` makeStableName f
        let h = hashStableName sn
            insert r = R.modifyIORef' rCache (IMap.insertWith (\_ old -> (sn, r) : old) h [(sn, r)])
        case (h `IMap.lookup` stored) >>= (sn `lookup`) of
          Just r  -> hit r
          Nothing -> miss insert
{-# INLINE lookupCache #-}

-- | Representation of SMTLib Program versions. As of June 2015, we're dropping support
-- for SMTLib1, and supporting SMTLib2 only. We keep this data-type around in case
-- SMTLib3 comes along and we want to support 2 and 3 simultaneously.
data SMTLibVersion = SMTLib2
                   deriving (Bounded, Enum, Eq, Show)

-- | The extension associated with the version
smtLibVersionExtension :: SMTLibVersion -> String
smtLibVersionExtension SMTLib2 = "smt2"

-- | Representation of an SMT-Lib program. The second Text are the function definitions,
-- which is *replicated* in the first one. There are cases where that we need the second part on its own.
data SMTLibPgm = SMTLibPgm SMTLibVersion Text Text

instance NFData SMTLibVersion where rnf a                 = a `seq` ()
instance NFData SMTLibPgm     where rnf (SMTLibPgm v p d) = rnf v `seq` rnf p `seq` rnf d

instance Show SMTLibPgm where
  show (SMTLibPgm _ pgm _) = T.unpack pgm

-- | Extract the program text from an SMTLibPgm without converting to String.
smtLibPgmText :: SMTLibPgm -> Text
smtLibPgmText (SMTLibPgm _ pgm _) = pgm

-- Other Technicalities..
instance NFData GeneralizedCV where
  rnf (ExtendedCV e) = e `seq` ()
  rnf (RegularCV  c) = c `seq` ()

instance NFData NamedSymVar where
  rnf (NamedSymVar s n) = rnf s `seq` rnf n

instance NFData Result where
  rnf (Result hasQuants kindInfo qcInfo obs cgs inps consts tbls uis axs pgm cstr asserts outs)
        = rnf hasQuants `seq` rnf kindInfo `seq` rnf qcInfo  `seq` rnfObs     `seq` rnf cgs
                        `seq` rnf inps     `seq` rnf consts  `seq` rnf tbls
                        `seq` rnf uis      `seq` rnf axs     `seq` rnf pgm
                        `seq` rnf cstr     `seq` rnf asserts `seq` rnf outs
    where -- Observables carry a function, which we can only force to WHNF
          rnfObs = rnf [(n, sv) | (n, f, sv) <- obs, f `seq` True]

instance NFData SV           where rnf a          = seq a ()
instance NFData SBVExpr      where rnf a          = seq a ()
instance NFData Quantifier   where rnf a          = seq a ()
instance NFData SBVType      where rnf a          = seq a ()
instance NFData SBVPgm       where rnf a          = seq a ()
instance NFData (Cached a)   where rnf (Cached f) = f `seq` ()
instance NFData SVal         where rnf (SVal x y) = rnf x `seq` rnf y

instance NFData SMTResult where
  rnf (Unsatisfiable _   m   ) = rnf m
  rnf (Satisfiable   _   m   ) = rnf m
  rnf (DeltaSat      _ p m   ) = rnf m `seq` rnf p
  rnf (SatExtField   _   m   ) = rnf m
  rnf (Unknown       _   m   ) = rnf m
  rnf (ProofError    _   m mr) = rnf m `seq` rnf mr

instance NFData SMTModel where
  rnf (SMTModel objs bndgs assocs uifuns uibndgs) = rnf objs `seq` rnf bndgs `seq` rnf assocs `seq` rnf uifuns `seq` rnf uibndgs

instance NFData SMTScript where
  rnf (SMTScript b m) = rnf b `seq` rnf m

-- | Translation tricks needed for specific capabilities afforded by each solver
data SolverCapabilities = SolverCapabilities {
         supportsQuantifiers     :: Bool           -- ^ Supports SMT-Lib2 style quantifiers?
       , supportsDefineFun       :: Bool           -- ^ Supports define-fun construct?
       , supportsDistinct        :: Bool           -- ^ Supports calls to distinct?
       , supportsBitVectors      :: Bool           -- ^ Supports bit-vectors?
       , supportsADTs            :: Bool           -- ^ Supports SMT-Lib2 style uninterpreted-sorts and ADTs
       , supportsUnboundedInts   :: Bool           -- ^ Supports unbounded integers?
       , supportsReals           :: Bool           -- ^ Supports reals?
       , supportsApproxReals     :: Bool           -- ^ Supports printing of approximations of reals?
       , supportsDeltaSat        :: Maybe String   -- ^ Supports delta-satisfiability? (With given precision query)
       , supportsIEEE754         :: Bool           -- ^ Supports floating point numbers?
       , supportsChars           :: Bool           -- ^ Supports Z3's @Unicode@ sort and @(_ Char n)@ literals. Independent of string support.
       , supportsSets            :: Bool           -- ^ Supports set operations?
       , supportsOptimization    :: Bool           -- ^ Supports optimization routines?
       , supportsPseudoBooleans  :: Bool           -- ^ Supports pseudo-boolean operations?
       , supportsCustomQueries   :: Bool           -- ^ Supports interactive queries per SMT-Lib?
       , supportsGlobalDecls     :: Bool           -- ^ Supports global declarations? (Needed for push-pop.)
       , supportsDataTypes       :: Bool           -- ^ Supports datatypes?
       , supportsLambdas         :: Bool           -- ^ Does it support lambdas?
       , supportsSpecialRels     :: Bool           -- ^ Does it support special relations (orders, transitive closure etc.)
       , supportsDirectTesters   :: Bool           -- ^ Supports data-type testers without full ascription?
       , supportsFlattenedModels :: Maybe [String] -- ^ Supports flattened model output? (With given config lines.)
       }

-- | Solver configuration. See also 'Data.SBV.z3', 'Data.SBV.yices', 'Data.SBV.cvc5', 'Data.SBV.boolector', 'Data.SBV.mathSAT', etc.
-- which are instantiations of this type for those solvers, with reasonable defaults. In particular, custom configuration can be
-- created by varying those values. (Such as @z3{verbose=True}@.)
--
-- Most fields are self explanatory. The notion of precision for printing algebraic reals stems from the fact that such values does
-- not necessarily have finite decimal representations, and hence we have to stop printing at some depth. It is important to
-- emphasize that such values always have infinite precision internally. The issue is merely with how we print such an infinite
-- precision value on the screen. The field 'printRealPrec' controls the printing precision, by specifying the number of digits after
-- the decimal point. The default value is 16, but it can be set to any positive integer.
--
-- When printing, SBV will add the suffix @...@ at the end of a real-value, if the given bound is not sufficient to represent the real-value
-- exactly. Otherwise, the number will be written out in standard decimal notation. Note that SBV will always print the whole value if it
-- is precise (i.e., if it fits in a finite number of digits), regardless of the precision limit. The limit only applies if the representation
-- of the real value is not finite, i.e., if it is not rational.
--
-- The 'printBase' field can be used to print numbers in base 2, 10, or 16.
--
-- The 'crackNum' field can be used to display numbers in detail, all its bits and how they are laid out in memory. Works with all bounded number types
-- (i.e., SWord and SInt), but also with floats. It is particularly useful with floating-point numbers, as it shows you how they are laid out in
-- memory following the IEEE754 rules.
data SMTConfig = SMTConfig {
         verbose                     :: Bool                -- ^ Debug mode
       , timing                      :: Timing              -- ^ Print timing information on how long different phases took (construction, solving, etc.)
       , printBase                   :: Int                 -- ^ Print integral literals in this base (2, 10, and 16 are supported.)
       , printRealPrec               :: Int                 -- ^ Print algebraic real values with this precision. (SReal, default: 16)
       , crackNum                    :: Bool                -- ^ For each numeric value, show it in detail in the model with its bits spliced out. Good for floats.
       , crackNumSurfaceVals         :: [(String, Integer)] -- ^ For crackNum: The surface representation of variables, if available
       , satCmd                      :: String              -- ^ Usually "(check-sat)". However, users might tweak it based on solver characteristics.
       , allSatMaxModelCount         :: Maybe Int           -- ^ In a 'Data.SBV.allSat' call, return at most this many models. If nothing, return all.
       , allSatPrintAlong            :: Bool                -- ^ In a 'Data.SBV.allSat' call, print models as they are found.
       , allSatTrackUFs              :: Bool                -- ^ In a 'Data.SBV.allSat' call, should we try to extract values of uninterpreted functions?
       , isNonModelVar               :: String -> Bool      -- ^ When constructing a model, ignore variables whose name satisfy this predicate. (Default: (const False), i.e., don't ignore anything)
       , validateModel               :: Bool                -- ^ If set, SBV will attempt to validate the model it gets back from the solver. (Models obtained in custom queries are not validated.)
       , optimizeValidateConstraints :: Bool                -- ^ Validate optimization results. NB: Does NOT make sure the model is optimal, just checks they satisfy the constraints.
       , transcript                  :: Maybe FilePath      -- ^ If Just, the entire interaction will be recorded as a playable file (for debugging purposes mostly)
       , smtLibVersion               :: SMTLibVersion       -- ^ What version of SMT-lib we use for the tool
       , dsatPrecision               :: Maybe Double        -- ^ Delta-sat precision
       , solver                      :: SMTSolver           -- ^ The actual SMT solver.
       , extraArgs                   :: [String]            -- ^ Extra command line arguments to pass to the solver.
       , roundingMode                :: RoundingMode        -- ^ Rounding mode to use for floating-point calculations. Defaults to RNE.
       , solverSetOptions            :: [SMTOption]         -- ^ Options to set as we start the solver
       , smtLib2Compliant            :: Bool                -- ^ Ask the solver to be strictly SMTLib2 compliant. (Default: True.)
       , ignoreExitCode              :: Bool                -- ^ If true, we shall ignore the exit code upon exit. Otherwise we require ExitSuccess.
       , redirectVerbose             :: Maybe FilePath      -- ^ Redirect the verbose output to this file if given. If Nothing, stdout is implied.
       , firstifyUniqueLen           :: Int                 -- ^ Unique length used for firstified higher-order function names
       , tpOptions                   :: TPOptions           -- ^ TP specific options
       }

-- | Configuration for TP
data TPOptions = TPOptions {
         ribbonLength          :: Int            -- ^ Line length for TP proofs
       , quiet                 :: Bool           -- ^ No messages what-so-ever for successful steps. (Will print if something fails)
       , printAsms             :: Bool           -- ^ Print assumptions as they are proven as separate steps.
       , printStats            :: Bool           -- ^ Print time/statistics. If quiet is True, then measureTime is ignored.
       , measuresBeingVerified :: Set.Set String -- ^ Functions whose termination is currently being established. Nothing that takes
                                                 -- part in that argument (measure, contract, measure helpers) may refer to them.
       }

-- | A function that SBV takes on faith: We do not know that there is a function satisfying its defining equation.
data Unchecked = UncheckedTermination               -- ^ Defined via @smtFunctionNoTermination@: It may or may not terminate.
               | UncheckedProductive String [String] -- ^ Defined via @smtProductiveFunction@. We keep its SMTLib name, and the SMTLib
                                                    -- names of the functions it calls unconditionally, i.e., regardless of its input.

-- | Classify the functions we take on faith. The boolean is 'True' if the function is certainly infinite, i.e., if it
-- produces an infinite value for all inputs. This is the case for a productive function that unconditionally calls
-- a function that is itself certainly infinite. (Most commonly itself, as in @nats n = n .: nats (n+1)@.) Since the values
-- we work with are all finite (sequences, algebraic data types), no function can satisfy the defining equation of such a
-- function. Other productive functions have a base case, hence they might very well be terminating on the inputs of interest.
uncheckedFunctions :: Map.Map String Unchecked -> [(String, Bool)]
uncheckedFunctions m = [(nm, certainlyInfinite u) | (nm, u) <- Map.toList m]
  where certainlyInfinite UncheckedTermination       = False
        certainlyInfinite (UncheckedProductive me _) = me `Set.member` infinite

        -- Greatest fixed-point: Start with all productive functions, and keep removing those that
        -- do not unconditionally call a function that remains.
        infinite = go (Set.fromList [me | UncheckedProductive me _ <- Map.elems m])
          where go cur | nxt == cur = cur
                       | True        = go nxt
                  where nxt = Set.fromList [me | UncheckedProductive me calls <- Map.elems m, me `Set.member` cur, any (`Set.member` cur) calls]

-- | Make sure a termination argument stands on its own feet. While we are establishing the termination of a
-- function (i.e., 'measuresBeingVerified' is not empty), the session at hand is part of that argument: It is
-- either the measure check itself, or the proof of a measure helper. Such a session must not refer to the
-- function whose termination is being established, as that would be assuming what we are trying to prove.
-- For the very same reason, it can't refer to functions whose termination was never checked.
checkMeasureContext :: SMTConfig -> State -> IO ()
checkMeasureContext SMTConfig{tpOptions = TPOptions{measuresBeingVerified}} st
  | Set.null measuresBeingVerified
  = pure ()
  | True
  = do defns  <- readIORef (rDefns st)
       noTerm <- readIORef (rNoTermCheckFunctions st)

       let being    = Set.toAscList measuresBeingVerified
           circular = [f | f <- being, barify f `Map.member` defns]
           pretty m = case break (== '@') m of
                        (nm, '@':'(':tp) | not (null tp) -> reverse (dropWhile (== ' ') (reverse nm)) ++ " :: " ++ init tp
                        _                                -> m
           fnLines tag fs = ["***   " ++ tag ++ pretty f | f <- fs]

       unless (null circular) $
          error $ unlines $  [ ""
                             , "*** Data.SBV: Circular termination argument."
                             , "***"
                             ]
                          ++ fnLines "Function: " circular
                          ++ [ "***"
                             , "*** The measure, contract, or a measure helper of this function refers to the function"
                             , "*** itself. The termination of a function cannot be established by assuming it."
                             , "***"
                             , "*** If the termination argument depends on the results of recursive calls,"
                             , "*** use 'smtFunctionWithContract' to prove the needed property along with termination."
                             ]

       unless (Map.null noTerm) $
          error $ unlines $  [ ""
                             , "*** Data.SBV: Termination argument uses a function that is not known to terminate."
                             , "***"
                             ]
                          ++ fnLines "Function         : " being
                          ++ fnLines "Uses (unverified): " (Map.keys noTerm)
                          ++ [ "***"
                             , "*** Functions defined via 'smtFunctionNoTermination' or 'smtProductiveFunction'"
                             , "*** cannot be used in the measure, contract, or measure helpers of another function."
                             ]

-- | Ignore internal names and those the user told us to
mustIgnoreVar :: SMTConfig -> T.Text -> Bool
mustIgnoreVar cfg s = T.pack sbvHiddenPrefix `T.isPrefixOf` T.dropWhile (== '|') s || isNonModelVar cfg (T.unpack s)

-- | We show the name of the solver for the config. Arguably this is misleading, but better than nothing.
instance Show SMTConfig where
  show = show . name . solver

-- | Returns true if we have to perform validation
validationRequested :: SMTConfig -> Bool
validationRequested SMTConfig{validateModel, optimizeValidateConstraints} = validateModel || optimizeValidateConstraints

-- We're just seq'ing top-level here, it shouldn't really matter. (i.e., no need to go deeper.)
instance NFData SMTConfig where
  rnf SMTConfig{} = ()

-- | A model, as returned by a solver
data SMTModel = SMTModel {
       modelObjectives :: [(String, GeneralizedCV)]                                     -- ^ Mapping of symbolic values to objective values.
     , modelBindings   :: Maybe [(NamedSymVar, CV)]                                     -- ^ Mapping of input variables as reported by the solver. Only collected if model validation is requested.
     , modelAssocs     :: [(String, CV)]                                                -- ^ Mapping of symbolic values to constants.
     , modelUIFuns     :: [(String, (Bool, SBVType, Either String ([([CV], CV)], CV)))] -- ^ Mapping of uninterpreted functions to association lists in the model.
                                                                                        -- Note that an uninterpreted constant (function of arity 0) will be stored
                                                                                        -- in the 'modelAssocs' field. Left is used when the function returned is too
                                                                                        -- difficult for SBV to figure out what it means
     , modelUIBindings :: Maybe [(String, Either String ([([CV], CV)], CV))]           -- ^ Values of all uninterpreted constants and functions, used for model validation.
                                                                                        -- Only collected if model validation is requested. Constants are stored as functions
                                                                                        -- with no arguments, i.e., an empty table and the value as the default.
     }
     deriving Show

-- | The result of an SMT solver call. Each constructor is tagged with
-- the t'SMTConfig' that created it so that further tools can inspect it
-- and build layers of results, if needed. For ordinary uses of the library,
-- this type should not be needed, instead use the accessor functions on
-- it. (Custom Show instances and model extractors.)
data SMTResult = Unsatisfiable SMTConfig (Maybe [String])            -- ^ Unsatisfiable. If unsat-cores are enabled, they will be returned in the second parameter.
               | Satisfiable   SMTConfig SMTModel                    -- ^ Satisfiable with model
               | DeltaSat      SMTConfig (Maybe String) SMTModel     -- ^ Delta satisfiable with queried string if available and model
               | SatExtField   SMTConfig SMTModel                    -- ^ Prover returned a model, but in an extension field containing Infinite/epsilon
               | Unknown       SMTConfig SMTReasonUnknown            -- ^ Prover returned unknown, with the given reason
               | ProofError    SMTConfig [String] (Maybe SMTResult)  -- ^ Prover errored out, with possibly a bogus result

-- | A script, to be passed to the solver.
data SMTScript = SMTScript {
          scriptBody  :: String   -- ^ Initial feed
        , scriptModel :: [String] -- ^ Continuation script, to extract results
        }

-- | An SMT engine
type SMTEngine =  forall res.
                  SMTConfig         -- ^ current configuration
               -> State             -- ^ the state in which to run the engine
               -> Text              -- ^ program
               -> (State -> IO res) -- ^ continuation
               -> IO res

-- | Solvers that SBV is aware of
data Solver = ABC
            | Boolector
            | Bitwuzla
            | CVC5
            | DReal
            | MathSAT
            | Yices
            | Z3
            | OpenSMT
            deriving (Show, Enum, Bounded)

-- | An SMT solver
data SMTSolver = SMTSolver {
         name           :: Solver                -- ^ The solver in use
       , executable     :: String                -- ^ The path to its executable
       , preprocess     :: Text -> Text          -- ^ Each line sent to the solver will be passed through this function (typically id)
       , options        :: SMTConfig -> [String] -- ^ Options to provide to the solver
       , engine         :: SMTEngine             -- ^ The solver engine, responsible for interpreting solver output
       , capabilities   :: SolverCapabilities    -- ^ Various capabilities of the solver
       }

-- | Query execution context
data QueryContext = QuerySingleCheck    -- ^ The complete problem is known at translation time (sat, prove, their delta variants and benchmarks).
                  | QueryInternal       -- ^ SBV manages a session that may extend the problem, as in allSat or optimization.
                  | QueryExternal       -- ^ The user drives the session with query inside runSMT or runSMTWith.

-- | Show instance for 'QueryContext', for debugging purposes
instance Show QueryContext where
   show QuerySingleCheck = "Single Check"
   show QueryInternal    = "Internal Query"
   show QueryExternal    = "User Query"

{- HLint ignore type FPOp "Use camelCase" -}
{- HLint ignore type PBOp "Use camelCase" -}
{- HLint ignore type OvOp "Use camelCase" -}
{- HLint ignore type NROp "Use camelCase" -}
