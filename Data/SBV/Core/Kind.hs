-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Core.Kind
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Internal data-structures for the sbv library
-----------------------------------------------------------------------------

{-# LANGUAGE CPP                  #-}
{-# LANGUAGE DataKinds            #-}
{-# LANGUAGE DeriveAnyClass       #-}
{-# LANGUAGE DeriveDataTypeable   #-}
{-# LANGUAGE DeriveGeneric        #-}
{-# LANGUAGE DeriveLift           #-}
{-# LANGUAGE FlexibleInstances    #-}
{-# LANGUAGE LambdaCase           #-}
{-# LANGUAGE OverloadedStrings    #-}
{-# LANGUAGE PatternSynonyms      #-}
{-# LANGUAGE ScopedTypeVariables  #-}
{-# LANGUAGE TypeApplications     #-}
{-# LANGUAGE TypeFamilies         #-}
{-# LANGUAGE TypeOperators        #-}
{-# LANGUAGE ViewPatterns         #-}
{-# LANGUAGE UndecidableInstances #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-orphans #-}

module Data.SBV.Core.Kind (
          Kind(KBool, KBounded, KUnbounded, KReal, KFloat, KDouble, KFP, KRational, KChar, KString, KVar, KApp, KADT, KList, KSet, KTuple, KArray)
        , HasKind(..), smtType, hasUninterpretedSorts
        , withADTDependencies, withADTOrigin, qualifiedADTName, adtOrigin, adtKindDependencies, adtDefinitions, resolveADT, sameModelKind, modelFieldKind
        , BVIsNonZero, ValidFloat, intOfProxy
        , showBaseKind, needsFlattening
        , eqCheckIsObjectEq, containsFloats, containsFloatsIn, isSomeKindOfFloat, expandKinds
        , byName, recursiveADTs, validityInstances, needsValidityIn
        , needsValidity, containsRational, containsRationalIn, containsArrayOrSet, containsRestrictedIndexArray
        , substituteADTVars
        , kRoundingMode
        ) where

import qualified Data.Generics as G (Data(..), DataType, Constr, Fixity(Prefix), mkConstr, mkDataType, dataTypeName, tyconUQname)

import Data.Char (isSpace)
import Data.Int
import Data.Word
import Data.SBV.Core.AlgReals
import Data.Text (Text)
import qualified Data.Text as T

import Data.Proxy
import Data.Kind

import Data.List (intercalate, sort)
import Control.DeepSeq (NFData)

import Data.Containers.ListUtils (nubOrd)
import qualified Data.Graph as DG
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Data.Typeable (Typeable)
import Data.Type.Bool
import Data.Type.Equality

import GHC.TypeLits

import Data.SBV.Utils.Lib     (isKString, showText)
import Data.SBV.Utils.Numeric (RoundingMode)

import GHC.Generics (Generic)
import qualified Language.Haskell.TH.Syntax as TH
import qualified Data.Generics.Uniplate.Data as G

-- | Kind of symbolic value
data Kind =
          -- Base types
            KBool

          -- Word and Int. Boolean is True for Int.
          | KBounded !Bool !Int

          -- Unbounded integers
          | KUnbounded

          -- Reals
          | KReal

          -- Floats, standard and generalized
          | KFloat
          | KDouble
          | KFP !Int !Int

          -- Rationals
          | KRational

          -- Chars and strings
          | KChar
          | KString

          -- Algebraic datatypes
          | KVar String         -- only used temporarily during ADT construction
          | KApp String [Kind]  -- Application of a constructor to a bunch of types
          | KADTWithDependencies String
                 [(String, Kind)]   -- Parameters, applied to these args
                 [(String, [Kind])] -- Constructors, and their fields
                 ADTDependencies   -- Additional declarations needed to register this type

          -- Collections
          | KList Kind
          | KSet  Kind
          | KTuple [Kind]

          -- Arrays
          | KArray  Kind Kind
          deriving (Eq, Ord, G.Data, NFData, Generic, TH.Lift)

-- | Compatibility constructor and pattern for an ADT kind. Registration
-- metadata does not change its symbolic identity or constructor fields.
pattern KADT :: String -> [(String, Kind)] -> [(String, [Kind])] -> Kind
pattern KADT typeName parameters constructors <- KADTWithDependencies typeName parameters constructors _
  where KADT typeName parameters constructors = KADTWithDependencies typeName parameters constructors (ADTDependencies Nothing [])

{-# COMPLETE KBool, KBounded, KUnbounded, KReal, KFloat, KDouble, KFP, KRational, KChar, KString, KVar, KApp, KADT, KList, KSet, KTuple, KArray #-}

-- | The defining Haskell type (when known) and a finite set of independent ADT declaration templates. These are
-- registration metadata, not children of the annotated type: generic kind
-- traversal and type-variable substitution must not enter their scopes.
data ADTDependencies = ADTDependencies (Maybe String) [Kind]
                     deriving (NFData, Generic, TH.Lift)

-- | Registration metadata does not participate in kind equality.
-- Registration checks that each sort name has a single declaration.
instance Eq ADTDependencies where
  _ == _ = True

-- | Registration metadata does not participate in kind ordering.
-- This uses the same name-determined-schema invariant as the equality instance.
instance Ord ADTDependencies where
  compare _ _ = EQ

-- | Keep independent declaration scopes opaque to generic transformations.
-- Reconstructing the metadata's nullary generic representation yields the
-- empty annotation; ordinary traversals preserve the existing annotation.
instance G.Data ADTDependencies where
  gfoldl     _ z   = z
  gunfold    _ z _ = z (ADTDependencies Nothing [])
  toConstr   _     = adtDependenciesConstr
  dataTypeOf _     = adtDependenciesDataType

-- | Opaque generic datatype for ADT registration metadata.
adtDependenciesDataType :: G.DataType
adtDependenciesDataType = G.mkDataType "Data.SBV.Core.Kind.ADTDependencies" [adtDependenciesConstr]

-- | Nullary generic constructor for ADT registration metadata.
adtDependenciesConstr :: G.Constr
adtDependenciesConstr = G.mkConstr adtDependenciesDataType "ADTDependencies" [] G.Prefix

-- | Keep the qualified Haskell name for detecting clashes, even for
-- uninterpreted sorts, which have no constructors to distinguish them.
withADTOrigin :: String -> Kind -> Kind
withADTOrigin origin (KADTWithDependencies n ps cs (ADTDependencies _ ds))
  = KADTWithDependencies n ps cs (ADTDependencies (Just origin) ds)
withADTOrigin _ k = error $ "SBV: Expected an ADT kind when recording its origin, received " ++ show k

-- | Include the package as well as the module when identifying an ADT.
qualifiedADTName :: TH.Name -> String
qualifiedADTName nm = maybe "" (++ ":") (TH.namePackage nm) ++ show nm

-- | Manually built kinds have no Haskell origin.
adtOrigin :: Kind -> Maybe String
adtOrigin (KADTWithDependencies _ _ _ (ADTDependencies origin _)) = origin
adtOrigin _                                                      = Nothing

-- | Attach the complete dependency registry generated by 'Data.SBV.mkSymbolic'.
-- Strip annotations throughout each dependency so mutually recursive kinds
-- remain finite even when recursion passes through a datatype parameter.
withADTDependencies :: [Kind] -> Kind -> Kind
withADTDependencies dependencies k@(KADT typeName parameters constructors)
  = KADTWithDependencies typeName parameters constructors (ADTDependencies (adtOrigin k) (map (G.transform strip) dependencies))
  where strip d@(KADT n ps cs) = KADTWithDependencies n ps cs (ADTDependencies (adtOrigin d) [])
        strip kind             = kind
withADTDependencies _ kind = error $ "SBV: Expected an ADT kind when attaching dependencies, received " ++ show kind

-- | Return the independent declaration templates needed to register an ADT.
adtKindDependencies :: Kind -> [Kind]
adtKindDependencies (KADTWithDependencies _ _ _ (ADTDependencies _ dependencies)) = dependencies
adtKindDependencies _ = []

-- | Definitions in scope for a kind. The dependency lists are already transitive.
adtDefinitions :: Kind -> [Kind]
adtDefinitions k = concat [a : adtKindDependencies a | a@KADT{} <- G.universe k]

-- | A type requested after solving need never have been registered. Check the
-- qualified names of its ADTs as well, since 'Kind' equality ignores them.
sameModelKind :: Kind -> Kind -> Bool
sameModelKind a b = a == b && origins a == origins b
  where origins = map adtOrigin . adtDefinitions

-- | Instantiate a reference using its actual arguments. Registration may have
-- seen a different instance of the same type, so only use its parameter names.
resolveADT :: [Kind] -> String -> [Kind] -> Kind
resolveADT defs n args = case [(ps, cs) | KADT m ps cs <- defs, n == m] of
   (ps, cs) : _ | length ps == length args -> KADT n (zip (map fst ps) args) cs
                | True -> error $ "Data.SBV: Wrong number of type arguments for " ++ n
   [] -> error $ "Data.SBV: Missing ADT definition for " ++ n

-- | A field decoded from a model can refer to declarations in its parent.
-- Before using it as a standalone symbolic expression, restore those
-- declarations and their Haskell origins. Expand only the type application
-- and its arguments, leaving recursive references in the schema alone.
modelFieldKind :: [Kind] -> Kind -> Kind
modelFieldKind defs = G.transform expand . byName
  where expand (KApp n args) = withADTDependencies defs $ case lookup n origins of
                                 Just origin -> withADTOrigin origin k
                                 Nothing     -> k
          where k = resolveADT defs n args
        expand k = k
        origins = [(n, origin) | d@(KADT n _ _) <- defs, Just origin <- [adtOrigin d]]

-- | Built in kind for rounding mode
kRoundingMode :: Kind
kRoundingMode = KADT "RoundingMode" [] (map (\r -> (show r, [])) [minBound .. maxBound :: RoundingMode])

-- | Expand such that the resulting list has all the kinds we touch
expandKinds :: Kind -> [Kind]
expandKinds = sort . nubOrd . G.universe

-- | For an ADT kind, substitute kinds for the variables.
substituteADTVars :: String -> [(String, Kind)] -> Kind -> Kind
substituteADTVars t dict = G.transform sub
  where sub :: Kind -> Kind
        sub (KVar v)
          | Just k <- v `lookup` dict = k
          | True                      = error $ "Data.SBV.ADT: Kind find variable in param subst: " ++ show (t, v, dict)
        sub k = k

-- | The interesting about the show instance is that it can tell apart two kinds nicely. Otherwise the string produced isn't parsed back.
instance Show Kind where
  show (KVar s)           = s
  show KBool              = "SBool"
  show (KBounded False n) = pickType n "SWord" "SWord " ++ show n
  show (KBounded True n)  = pickType n "SInt"  "SInt "  ++ show n
  show KUnbounded         = "SInteger"
  show KReal              = "SReal"
  show (KApp c ks)        = unwords (c : map (T.unpack . kindParen . showBaseKind      )  ks)
  show (KADT s pks _)     = unwords (s : map (T.unpack . kindParen . showBaseKind . snd) pks)
  show KFloat             = "SFloat"
  show KDouble            = "SDouble"
  show (KFP eb sb)        = "SFloatingPoint " ++ show eb ++ " " ++ show sb
  show KString            = "SString"
  show KChar              = "SChar"
  show (KList e)          = "[" ++ show e ++ "]"
  show (KSet  e)          = "{" ++ show e ++ "}"
  show (KTuple m)         = "(" ++ intercalate ", " (show <$> m) ++ ")"
  show KRational          = "SRational"
  show (KArray k1 k2)     = "SArray "  ++ T.unpack (kindParen (showBaseKind k1)) ++ " " ++ T.unpack (kindParen (showBaseKind k2))

-- | A version of show for kinds that says Bool instead of SBool, Float instead of SFloat, etc.
showBaseKind :: Kind -> Text
showBaseKind = sh
  where sh (KVar s)           = T.pack s
        sh k@KBool            = noS (showText k)
        sh (KBounded False n) = T.pack (pickType n "Word" "WordN ") <> showText n
        sh (KBounded True n)  = T.pack (pickType n "Int"  "IntN ")  <> showText n
        sh (KApp s ks)        = T.unwords (T.pack s : map (kindParen . sh) ks)
        sh k@KUnbounded       = noS (showText k)
        sh k@KReal            = noS (showText k)
        sh k@KADT{}           = showText k     -- Leave user-sorts untouched!
        sh k@KFloat           = noS (showText k)
        sh k@KDouble          = noS (showText k)
        sh k@KFP{}            = noS (showText k)
        sh k@KChar            = noS (showText k)
        sh k@KString          = noS (showText k)
        sh KRational          = "Rational"
        sh (KList k)          = "[" <> sh k <> "]"
        sh (KSet k)           = "{" <> sh k <> "}"
        sh (KTuple ks)        = "(" <> T.intercalate ", " (map sh ks) <> ")"
        sh (KArray  k1 k2)    = "Array "  <> kindParen (sh k1) <> " " <> kindParen (sh k2)

        -- Drop the initial S if it's there
        noS s = case T.uncons s of
                  Just ('S', rest) -> rest
                  _                -> s

-- For historical reasons, we show 8-16-32-64 bit values with no space; others with a space.
pickType :: Int -> String -> String -> String
pickType i standard other
  | i `elem` [8, 16, 32, 64] = standard
  | True                     = other

-- | Put parens if necessary. This test is rather crummy, but seems to work ok
kindParen :: Text -> Text
kindParen s = case T.uncons s of
                Just ('[', _) -> s
                Just ('(', _) -> s
                _             -> if T.any isSpace s
                                 then T.singleton '(' <> s <> T.singleton ')'
                                 else s

-- | How the type maps to SMT land
smtType :: Kind -> Text
smtType (KVar s)        = T.pack s
smtType KBool           = "Bool"
smtType (KBounded _ sz) = "(_ BitVec " <> showText sz <> ")"
smtType KUnbounded      = "Int"
smtType KReal           = "Real"
smtType KFloat          = "(_ FloatingPoint  8 24)"
smtType KDouble         = "(_ FloatingPoint 11 53)"
smtType (KFP eb sb)     = "(_ FloatingPoint " <> showText eb <> " " <> showText sb <> ")"
smtType KString         = "String"
smtType KChar           = "Unicode"
smtType (KList k)       = "(Seq "   <> smtType k <> ")"
smtType (KSet  k)       = "(Array " <> smtType k <> " Bool)"
smtType (KApp s ks)     = kindParen $ T.unwords (T.pack s : map smtType          ks)
smtType (KADT s pks _)  = kindParen $ T.unwords (T.pack s : map (smtType . snd) pks)
smtType (KTuple [])     = "SBVTuple0"
smtType (KTuple kinds)  = "(SBVTuple" <> showText (length kinds) <> " " <> T.unwords (smtType <$> kinds) <> ")"
smtType KRational       = "Real"         -- restricted to rational values, see kindRestrictions in SMTLib2
smtType (KArray  k1 k2) = "(Array " <> smtType k1 <> " " <> smtType k2 <> ")"

instance Eq G.DataType where
   a == b = G.tyconUQname (G.dataTypeName a) == G.tyconUQname (G.dataTypeName b)

instance Ord G.DataType where
   a `compare` b = G.tyconUQname (G.dataTypeName a) `compare` G.tyconUQname (G.dataTypeName b)

-- | Does this kind represent a signed quantity?
kindHasSign :: Kind -> Bool
kindHasSign = \case KVar _       -> False
                    KBool        -> False
                    KBounded b _ -> b
                    KUnbounded   -> True
                    KReal        -> True
                    KFloat       -> True
                    KDouble      -> True
                    KFP{}        -> True
                    KRational    -> True
                    KApp{}       -> False
                    KADT{}       -> False
                    KString      -> False
                    KChar        -> False
                    KList{}      -> False
                    KSet{}       -> False
                    KTuple{}     -> False
                    KArray{}     -> False

-- | A class for capturing values that have a sign and a size (finite or infinite)
-- minimal complete definition: kindOf, unless you can take advantage of the default
-- signature: This class can be automatically derived for data-types that have
-- a 'G.Data' instance; this is useful for creating uninterpreted sorts. So, in
-- reality, end users should almost never need to define any methods.
class HasKind a where
  kindOf          :: a -> Kind
  hasSign         :: a -> Bool
  intSizeOf       :: a -> Int
  isBoolean       :: a -> Bool
  isBounded       :: a -> Bool   -- NB. This really means word/int; i.e., Real/Float will test False
  isReal          :: a -> Bool
  isFloat         :: a -> Bool
  isDouble        :: a -> Bool
  isRational      :: a -> Bool
  isFP            :: a -> Bool
  isUnbounded     :: a -> Bool
  isADT           :: a -> Bool
  isChar          :: a -> Bool
  isString        :: a -> Bool
  isList          :: a -> Bool
  isSet           :: a -> Bool
  isTuple         :: a -> Bool
  isArray         :: a -> Bool
  isRoundingMode  :: a -> Bool
  isUninterpreted :: a -> Bool

  showType        :: a -> String

  -- defaults
  hasSign x = kindHasSign (kindOf x)

  intSizeOf x = case kindOf x of
                  KVar{}        -> error "SBV.HasKind.intSizeOf(KVar)"
                  KBool         -> error "SBV.HasKind.intSizeOf((S)Bool)"
                  KBounded _ s  -> s
                  KUnbounded    -> error "SBV.HasKind.intSizeOf((S)Integer)"
                  KReal         -> error "SBV.HasKind.intSizeOf((S)Real)"
                  KFloat        -> 32
                  KDouble       -> 64
                  KFP i j       -> i + j
                  KRational     -> error "SBV.HasKind.intSizeOf((S)Rational)"
                  KApp s _      -> error $ "SBV.HasKind.intSizeOf: Type application: "    ++ s
                  KADT s _ _    -> error $ "SBV.HasKind.intSizeOf: Algebraic data type: " ++ s
                  KString       -> error "SBV.HasKind.intSizeOf((S)Double)"
                  KChar         -> error "SBV.HasKind.intSizeOf((S)Char)"
                  KList ek      -> error $ "SBV.HasKind.intSizeOf((S)List)"   ++ show ek
                  KSet  ek      -> error $ "SBV.HasKind.intSizeOf((S)Set)"    ++ show ek
                  KTuple tys    -> error $ "SBV.HasKind.intSizeOf((S)Tuple)"  ++ show tys
                  KArray  k1 k2 -> error $ "SBV.HasKind.intSizeOf((S)Array)"  ++ show (k1, k2)

  isBoolean       (kindOf -> KBool{})      = True
  isBoolean       _                        = False

  isBounded       (kindOf -> KBounded{})   = True
  isBounded       _                        = False

  isReal          (kindOf -> KReal{})      = True
  isReal          _                        = False

  isFloat         (kindOf -> KFloat{})     = True
  isFloat         _                        = False

  isDouble        (kindOf -> KDouble{})    = True
  isDouble        _                        = False

  isFP            (kindOf -> KFP{})        = True
  isFP            _                        = False

  isRational      (kindOf -> KRational{})  = True
  isRational      _                        = False

  isUnbounded     (kindOf -> KUnbounded{}) = True
  isUnbounded     _                        = False

  isADT           (kindOf -> KADT{})       = True
  isADT           _                        = False

  isChar          (kindOf -> KChar{})      = True
  isChar          _                        = False

  isString        (kindOf -> KString{})    = True
  isString        _                        = False

  isList          (kindOf -> KList{})      = True
  isList          _                        = False

  isSet           (kindOf -> KSet{})       = True
  isSet           _                        = False

  isTuple         (kindOf -> KTuple{})     = True
  isTuple         _                        = False

  isArray         (kindOf -> KArray{})     = True
  isArray         _                        = False

  -- Derived kinds
  isRoundingMode  (kindOf -> k)            = k == kRoundingMode
  isUninterpreted (kindOf -> k)            = case k of
                                               KADT _ [] [] -> True
                                               _            -> False

  showType = show . kindOf

  {-# MINIMAL kindOf #-}

-- | This instance allows us to use the `kindOf (Proxy @a)` idiom instead of
-- the `kindOf (undefined :: a)`, which is safer and looks more idiomatic.
instance HasKind a => HasKind (Proxy a) where
  kindOf _ = kindOf (undefined :: a)

instance HasKind Bool         where kindOf _ = KBool
instance HasKind Int8         where kindOf _ = KBounded True  8
instance HasKind Word8        where kindOf _ = KBounded False 8
instance HasKind Int16        where kindOf _ = KBounded True  16
instance HasKind Word16       where kindOf _ = KBounded False 16
instance HasKind Int32        where kindOf _ = KBounded True  32
instance HasKind Word32       where kindOf _ = KBounded False 32
instance HasKind Int64        where kindOf _ = KBounded True  64
instance HasKind Word64       where kindOf _ = KBounded False 64
instance HasKind Integer      where kindOf _ = KUnbounded
instance HasKind AlgReal      where kindOf _ = KReal
instance HasKind Rational     where kindOf _ = KRational
instance HasKind Float        where kindOf _ = KFloat
instance HasKind Double       where kindOf _ = KDouble
instance HasKind Char         where kindOf _ = KChar
instance HasKind RoundingMode where kindOf _ = kRoundingMode

-- | Grab the bit-size from the proxy. If the nat is too large to fit in an int,
-- we throw an error. (This would mean too big of a bit-size, that we can't
-- really deal with in any practical realm.) In fact, even the range allowed
-- by this conversion (i.e., the entire range of a 64-bit int) is just impractical,
-- but it's hard to come up with a better bound.
intOfProxy :: KnownNat n => Proxy n -> Int
intOfProxy p
  | iv == fromIntegral r = r
  | True                 = error $ unlines [ "Data.SBV: Too large bit-vector size: " ++ show iv
                                           , ""
                                           , "No reasonable proof can be performed with such large bit vectors involved,"
                                           , "So, cowardly refusing to proceed any further! Please file this as a"
                                           , "feature request."
                                           ]
  where iv :: Integer
        iv = natVal p

        r :: Int
        r  = fromEnum iv

-- | What can make a field match a query? A match in the definition itself,
-- a stored parameter, or a parameter used as the element of a set. The last
-- case matters because sets of floats need restrictions, while floats do not.
-- InIndex records that a path to the match crosses an array index.
-- Mark a path at most once so recursive declarations still converge.
data Match = Found | Stored String | SetOf String | InIndex Match deriving (Eq, Ord)

-- Value restrictions on an array apply to the result of a read. Comparisons
-- and the checks for set complements also have to consider the index type.
data ArrayFields = ValuesOnly | KeysAndValues | InsideIndex

-- | Search the fields that can actually occur in a value. Compute the least
-- fixed point on the finite declaration templates, without expanding recursive
-- applications at ever larger types. For example, in
--
-- @data Loop a = Step (Loop (a, a)) Integer | Done@
--
-- the parameter never gets stored. Adding a field of type @a@ would make it
-- stored, including in every other type that passes a parameter to Loop.
anyStored :: ArrayFields -> [Kind] -> (Kind -> Bool) -> Kind -> Bool
anyStored arrays env matches k = target `Set.member` fields summaries k
  where target = case arrays of
                   InsideIndex -> InIndex Found
                   _           -> Found
        mark m@InIndex{} = m
        mark m           = InIndex m

        defs = adtDefinitions k ++ env
        schemas = Map.fromList [(n, concatMap snd cs) | KADT n _ cs <- defs]
        summaries = settle (Set.empty <$ schemas)
        settle old | old == new = old
                   | True       = settle new
          where new = Map.map (Set.unions . map (fields old)) schemas

        fields table t
          | matches t = Set.singleton Found
          | True = case t of
              KVar v         -> Set.singleton (Stored v)
              KApp n args    -> fields table (resolveADT defs n args)
              KADT n ps _    -> Set.unions [instantiate m | m <- Set.toList (table Map.! n)]
                where instantiate Found       = Set.singleton Found
                      instantiate (Stored v)  = fields table (arg v)
                      instantiate (SetOf v)   = fields table (KSet (arg v))
                      instantiate (InIndex m) = Set.map mark (instantiate m)
                      arg v = case lookup v ps of
                                Just a  -> a
                                Nothing -> error $ "Data.SBV: Unbound type parameter " ++ v ++ " in " ++ n
              KList a        -> fields table a
              KSet (KVar v)  -> Set.singleton (SetOf v)
              KSet a         -> fields table a
              KTuple as      -> Set.unions (map (fields table) as)
              KArray i a     -> case arrays of
                                  ValuesOnly    -> fields table a
                                  KeysAndValues -> fields table i `Set.union` fields table a
                                  InsideIndex   -> Set.map mark (fields table i) `Set.union` fields table a
              _              -> Set.empty

-- | Does the solver admit values outside the domain of this type?
needsValidity :: Kind -> Bool
needsValidity = needsValidityIn []

-- | A field may only have a reference to its declaration, in the enclosing scope.
needsValidityIn :: [Kind] -> Kind -> Bool
needsValidityIn env = anyStored ValuesOnly env restricted

restricted :: Kind -> Bool
restricted (KSet e) = isSomeKindOfFloat e
restricted k        = k == KRational

-- | A restriction matters for array identity only below an index. For
-- example, @ArrayModel Integer Rational@ alone is fine, but it needs attention
-- if it is itself used as an index. Track that distinction through stored
-- parameters, including when a declaration uses a parameter as its key.
containsRestrictedIndexArray :: Kind -> Bool
containsRestrictedIndexArray = anyStored InsideIndex [] restricted

-- | A kind where each ADT is given by its name and the types it is applied to, leaving its definition out. This
-- is how we tell whether two ADT types are the same: A kind can have the definition, or only refer to it.
byName :: Kind -> Kind
byName = G.transform name
  where name (KADT n ps _) = KApp n (map snd ps)
        name o             = o

-- | Can making a value of the named ADT lead to the same ADT at larger and larger types, without end? The
-- argument has the definitions we know of. An example is @data T a = More (T (a, a)) | Done@: A value of
-- @T Bool@ can have one of @T (Bool, Bool)@ in it, and so on. For this, the ADT has to be recursive, and
-- a parameter has to get back to itself bigger than it was: In the definitions the ADT is recursive with,
-- we follow each parameter to the parameters it is passed to, noting if it is passed inside a larger type.
-- If a parameter of this ADT comes back to itself that way, then the ADT grows. In the example, @a@ is passed
-- to @a@ inside a tuple. Compare @data S a b = Some (S a (a, a)) | None@: There @a@ is passed to @b@ inside
-- a tuple, but @b@ is passed to nothing, so this stops at @S a (a, a)@. It has to be a parameter of this very
-- ADT: One it is recursive with can grow while this one does not, if the way back here is at a fixed type.
-- If we keep away from the ADTs that grow, no parameter comes back bigger, so there are only so many
-- types each parameter can be, and only so many types the ADTs come up at.
grows :: [Kind] -> String -> Bool
grows known ty = or [ from `elem` me : reach passes me && me `elem` to : reach passes to
                    | me <- [(ty, p) | p <- params ty]
                    , (from, to, True) <- passed
                    ]
  where -- The parameters of the given ADT
        params :: String -> [String]
        params n = concat $ take 1 [map fst ps | KADT n' ps _ <- known, n' == n]

        -- The ADTs that the definition of the given one mentions, each with the types it is applied to there
        uses :: String -> [(String, [Kind])]
        uses n = concat $ take 1 [[(m, as) | (_, fs) <- cs, f <- fs, KApp m as <- G.universe (byName f)] | KADT n' _ cs <- known, n' == n]

        -- What we get to from the given start, in one step or more
        reach :: Eq a => (a -> [a]) -> a -> [a]
        reach next = go [] . next
          where go seen []       = seen
                go seen (x : xs)
                  | x `elem` seen = go seen xs
                  | True          = go (x : seen) (xs ++ next x)

        -- The ADTs that the one we are asked about is recursive with, and itself
        group :: [String]
        group = ty : [n | n <- reach (map fst . uses) ty, ty `elem` reach (map fst . uses) n]

        -- A parameter of an ADT in the group, the parameter of an ADT in the group it is passed to, and
        -- whether it is passed inside a larger type, as opposed to on its own
        passed :: [((String, String), (String, String), Bool)]
        passed = [ ((n, var), (m, p), inside)
                 | n <- group
                 , (m, as) <- uses n
                 , m `elem` group
                 , (p, a) <- zip (params m) as
                 , let inside = case a of
                                  KVar{} -> False
                                  _      -> True
                 , KVar var <- G.universe a
                 ]

        passes :: (String, String) -> [(String, String)]
        passes from = [to | (f, to, _) <- passed, f == from]

-- | Recursion is a property of the declaration. A type nested in its own
-- arguments, e.g. Wrap (Wrap Char), need not be recursive.
recursiveADTs :: [Kind] -> [String]
recursiveADTs env = concat [ns | DG.CyclicSCC ns <- DG.stronglyConnComp nodes]
  where nodes = [(n, n, refs) | (n, refs) <- Map.toList edges]
        edges = Map.fromList [(n, [m | (_, fs) <- cs, fk <- fs, KApp m _ <- G.universe fk]) | KADT n _ cs <- env]

-- | Collect the concrete instances that need a validity predicate, their
-- declaration environments and the predicates they call. Inline acyclic
-- fields here just as in the SMT translation. Never expand the arguments
-- of an application on their own: a parameter may not be stored.
validityInstances :: [Kind] -> Kind -> Map.Map Kind ([Kind], [Kind])
validityInstances env k
  | null recursive = Map.empty
  | True           = collect Map.empty (refs (byName k))
  where recursive = recursiveADTs env

        collect seen [] = seen
        collect seen (a@(KApp n args) : rest)
          | Map.member a seen = collect seen rest
          | grows env n       = error $ "\n*** Data.SBV: Unsupported: " ++ show a ++ " is a growing recursive type with restricted fields."
                                    ++ "\n*** Checking its values would require infinitely many validity predicates."
          | True              = let deps = fields n args
                                in collect (Map.insert a (env, deps) seen) (deps ++ rest)
        collect _ (a : _) = error $ "Data.SBV: Expected an ADT application, got " ++ show a

        fields n args = case resolveADT env n args of
                           KADT _ ps cs -> concat [refs (substituteADTVars n ps f) | (_, fs) <- cs, f <- fs]
                           _            -> error "Data.SBV: Expected an ADT definition"

        refs a@(KApp n args)
          | n `notElem` recursive = fields n args
          | needsValidityIn env a = [a]
          | True                  = []
        refs (KList a)    = refs a
        refs (KSet a)     = refs a
        refs (KTuple as)  = concatMap refs as
        refs (KArray _ a) = refs a
        refs _            = []

-- | Set complements cannot include irrational reals in a Rational field.
containsRational :: Kind -> Bool
containsRational = containsRationalIn []

-- | A set decoded inside an ADT may refer to types declared by the enclosing value.
containsRationalIn :: [Kind] -> Kind -> Bool
containsRationalIn env = anyStored KeysAndValues env (== KRational)

-- | Arrays and sets can have different concrete representations of the same value.
containsArrayOrSet :: Kind -> Bool
containsArrayOrSet = anyStored KeysAndValues [] (\k -> isArray k || isSet k)

-- | Is this a type we can safely do equality on? Avoid floats (@NaN@ /= @NaN@,
-- @+0 = -0@), and reals due to the possible presence of non-exact rationals.
eqCheckIsObjectEq :: Kind -> Bool
eqCheckIsObjectEq = not . anyStored KeysAndValues [] (\k -> k == KReal || isSomeKindOfFloat k)

-- | Same as above, except only for floats
containsFloats :: Kind -> Bool
containsFloats = containsFloatsIn []

-- | When registering a field by itself, its definitions come from the enclosing ADT.
containsFloatsIn :: [Kind] -> Kind -> Bool
containsFloatsIn env = anyStored KeysAndValues env isSomeKindOfFloat

-- | Is some sort of a float?
isSomeKindOfFloat :: Kind -> Bool
isSomeKindOfFloat k = isFloat k || isDouble k || isFP k

-- | Do we have a completely uninterpreted sort lying around anywhere?
hasUninterpretedSorts :: Kind -> Bool
hasUninterpretedSorts = anyStored KeysAndValues [] isUninterpreted

instance (Typeable a, HasKind a) => HasKind [a] where
   kindOf x | isKString @[a] x = KString
            | True             = KList (kindOf (Proxy @a))

instance HasKind Kind where
  kindOf = id

instance HasKind () where
  kindOf _ = KTuple []

instance (HasKind a, HasKind b) => HasKind (a, b) where
  kindOf _ = KTuple [kindOf (Proxy @a), kindOf (Proxy @b)]

instance (HasKind a, HasKind b, HasKind c) => HasKind (a, b, c) where
  kindOf _ = KTuple [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c)]

instance (HasKind a, HasKind b, HasKind c, HasKind d) => HasKind (a, b, c, d) where
  kindOf _ = KTuple [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d)]

instance (HasKind a, HasKind b, HasKind c, HasKind d, HasKind e) => HasKind (a, b, c, d, e) where
  kindOf _ = KTuple [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e)]

instance (HasKind a, HasKind b, HasKind c, HasKind d, HasKind e, HasKind f) => HasKind (a, b, c, d, e, f) where
  kindOf _ = KTuple [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f)]

instance (HasKind a, HasKind b, HasKind c, HasKind d, HasKind e, HasKind f, HasKind g) => HasKind (a, b, c, d, e, f, g) where
  kindOf _ = KTuple [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @g)]

instance (HasKind a, HasKind b, HasKind c, HasKind d, HasKind e, HasKind f, HasKind g, HasKind h) => HasKind (a, b, c, d, e, f, g, h) where
  kindOf _ = KTuple [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @g), kindOf (Proxy @h)]

instance (HasKind a, HasKind b) => HasKind (a -> b) where
  kindOf _ = KArray (kindOf (Proxy @a)) (kindOf (Proxy @b))

-- | Should we ask the solver to flatten the output? This comes in handy so output is parseable
-- Essentially, we're being conservative here and simply requesting flattening anything that has
-- some structure to it.
needsFlattening :: Kind -> Bool
needsFlattening = any check . expandKinds
  where check KList{}     = True
        check KSet{}      = True
        check KTuple{}    = True
        check KArray{}    = True
        check KApp{}      = True
        check k@KADT{}    = not (isUninterpreted k || isRoundingMode k)

        -- no need to expand bases
        check KVar{}      = False
        check KBool       = False
        check KBounded{}  = False
        check KUnbounded  = False
        check KReal       = False
        check KFloat      = False
        check KDouble     = False
        check KFP{}       = False
        check KChar       = False
        check KString     = False
        check KRational   = False

-- | Catch 0-width cases
type BVZeroWidth = 'Text "Zero-width bit-vectors are not allowed."

-- | Type family to create the appropriate non-zero constraint
type family BVIsNonZero (arg :: Nat) :: Constraint where
   BVIsNonZero 0 = TypeError BVZeroWidth
   BVIsNonZero _ = ()

-- Allowed sizes for floats, imposed by LibBF.
--
-- NB. In LibBF bindings (and libbf itself as well), minimum number of exponent bits is specified as 3. But this
-- seems unnecessarily restrictive; that constant doesn't seem to be used anywhere, and furthermore my tests with sb = 2
-- didn't reveal anything going wrong. I emailed the author of libbf regarding this, and he said:
--
--   I had no clear reason to use BF_EXP_BITS_MIN = 3. So if "2" is OK then
--   why not. The important is that the basic operations are OK. It is likely
--   there are tricky cases in the transcendental operations but even with
--   large exponents libbf may have problems with them !
--
-- So, in SBV, we allow sb == 2. If this proves problematic, change the number below in definition of FP_MIN_EB to 3!
--
-- NB. It would be nice if we could use the LibBF constants expBitsMin, expBitsMax, precBitsMin, precBitsMax
-- for determining the valid range. Unfortunately this doesn't seem to be possible.
-- So, we use CPP to work-around that.
#define FP_MIN_EB 2
#define FP_MIN_SB 2
#if WORD_SIZE_IN_BITS == 64
#define FP_MAX_EB 61
#define FP_MAX_SB 4611686018427387902
#else
#define FP_MAX_EB 29
#define FP_MAX_SB 1073741822
#endif

-- | Catch an invalid FP.
type InvalidFloat (eb :: Nat) (sb :: Nat)
        =     'Text "Invalid floating point type `SFloatingPoint " ':<>: 'ShowType eb ':<>: 'Text " " ':<>: 'ShowType sb ':<>: 'Text "'"
        ':$$: 'Text ""
        ':$$: 'Text "A valid float of type 'SFloatingPoint eb sb' must satisfy:"
        ':$$: 'Text "     eb `elem` [" ':<>: 'ShowType FP_MIN_EB ':<>: 'Text " .. " ':<>: 'ShowType FP_MAX_EB ':<>: 'Text "]"
        ':$$: 'Text "     sb `elem` [" ':<>: 'ShowType FP_MIN_SB ':<>: 'Text " .. " ':<>: 'ShowType FP_MAX_SB ':<>: 'Text "]"
        ':$$: 'Text ""
        ':$$: 'Text "Given type falls outside of this range, or the sizes are not known naturals."

-- | A valid float has restrictions on eb/sb values.
-- NB. In the below encoding, I found that CPP is very finicky about substitution of the machine-dependent
-- macros. If you try to put the conditionals in the same line, it fails to substitute for some reason. Hence the awkward spacing.
-- Filed this as a bug report for CPPHS at <https://github.com/malcolmwallace/cpphs/issues/25>.
type family ValidFloat (eb :: Nat) (sb :: Nat) :: Constraint where
  ValidFloat (eb :: Nat) (sb :: Nat) = ( KnownNat eb
                                       , KnownNat sb
                                       , If (   (   eb `CmpNat` FP_MIN_EB == 'EQ
                                                 || eb `CmpNat` FP_MIN_EB == 'GT)
                                             && (   eb `CmpNat` FP_MAX_EB == 'EQ
                                                 || eb `CmpNat` FP_MAX_EB == 'LT)
                                             && (   sb `CmpNat` FP_MIN_SB == 'EQ
                                                 || sb `CmpNat` FP_MIN_SB == 'GT)
                                             && (   sb `CmpNat` FP_MAX_SB == 'EQ
                                                 || sb `CmpNat` FP_MAX_SB == 'LT))
                                            (() :: Constraint)
                                            (TypeError (InvalidFloat eb sb))
                                       )
