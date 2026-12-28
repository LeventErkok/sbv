-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.SMT.SMTLib2
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Conversion of symbolic programs to SMTLib format, Using v2 of the standard
-----------------------------------------------------------------------------

{-# LANGUAGE NamedFieldPuns      #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE ViewPatterns        #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.SMT.SMTLib2(cvt, cvtExp, cvtCV, cvtInc, IncCommand(..), renderInc, declUserFuns, constructTables, tableName, tableInitializer
                           , setSMTOption, kindRestrictions, declAssertions, definitionAssertions, smtAssert, trailingComment) where

import Control.Monad (mapAndUnzipM)
import Data.Char  (isPrint)
import Data.List  (intercalate, partition, nub, elemIndex)
import Data.Maybe (listToMaybe, catMaybes, isJust)

import qualified Data.Foldable as F (toList, foldl')
import qualified Data.Map.Strict      as M
import qualified Data.IntMap.Strict   as IM
import           Data.Set             (Set)
import qualified Data.Set             as Set
import qualified Data.Text            as T
import           Data.Text            (Text)

import Data.SBV.Core.Data
import Data.SBV.Core.Kind (smtType, needsFlattening, expandKinds, substituteADTVars, isSomeKindOfFloat, adtDefinitions, resolveADT, needsValidity
                          , needsValidityIn, recursiveADTs, byName)
import Data.SBV.Core.Concrete (setNonElements)
import Data.SBV.SMT.Rational (rationalRoot, scaleRationals)
import Data.SBV.SMT.SMTLibNames (sbvName, sbvHiddenName)
import Data.SBV.Core.SizedFloats (fpZero)
import Data.SBV.Control.Types

import Data.SBV.SMT.Utils

import Data.SBV.Core.Symbolic ( QueryContext(..), SetOp(..), getUserName, getUserName', getSV, regExpToSMTString, NROp(..), showNROp
                              , SMTDef(..), smtLambdaText, ResultInp(..), ProgInfo(..), SpecialRelOp(..), ADTOp(..)
                              )

import Data.SBV.Utils.PrettyNum (solverRoundingMode, cvToSMTLib, cvToSMTLibWith)
import Data.SBV.Utils.Lib       (showText)

import qualified Data.Generics.Uniplate.Data as G

import qualified Data.Graph as DG


-- Check that all ADT subkinds are registered. If not, tell the user to do so
-- NB. This should not be the case as we "automatically" register the subkinds
-- as we encounter them. But this is mostly a if-something-goes-wrong check.
checkKinds :: [Kind] -> Maybe String
checkKinds ks = case [m | m@(n, _) <- apps, n `notElem` defs] of
                  []       -> Nothing
                  xs@(f:_) -> let (h, cnt) = case [p | p@(_, i) <- xs, i > 0] of
                                               (p:_) -> p
                                               _     -> f
                                  plu | length xs > 1 = "s are"
                                      | True          = " is"
                                  msg = T.unlines $ [
                                      "Data.SBV.mkSymbolic: Impossible happened! Unregistered subkinds."
                                    , "***"
                                    , "*** The following kind" <> plu <> " not registered: " <> T.unwords (map (T.pack . fst) xs)
                                    , "***"
                                    , "*** Please report this as a bug."
                                    , "***"
                                    , "*** As a workaround, you can try registering each ADT subfield, using: "
                                    , "***"
                                    , "***    {-# LANGUAGE TypeApplications #-}"
                                    , "***"
                                    , "***    import Data.Proxy"
                                    , "***    registerType (Proxy @" <> mkProxy h cnt <> ")"
                                    ]
                                    ++ extras cnt
                                    ++ [ "***"
                                       , "*** Even if the workaround does the trick for you, it should not"
                                       , "*** be needed. Please report this as a bug!"
                                       ]
                              in Just $ T.unpack msg


  where apps = nub [(n, length as) | KApp n as <- concatMap expandKinds ks]
        defs = nub [n | KADT n _ _ <- ks]
        mkProxy h 0 = T.pack h
        mkProxy h n = "(" <> T.unwords (T.pack h : replicate n "Integer") <> ")"

        extras 0 = []
        extras _ = [ "***"
                   , "*** NB. You can use any base type as arguments, not just 'Integer'."
                   , "*** It does not need to match the actual use cases, just one instance"
                   , "*** at some base type is sufficent."
                   ]

-- | Translate a problem into an SMTLib2 script
cvt :: SMTLibConverter (Text, Text)
cvt ctx curProgInfo kindInfo isSat comments allInputs (_, consts) tbls uis defs (SBVPgm asgnsSeq) cstrs out cfg
   | Just s <- checkKinds allKinds
   = error s
   | True
   = (T.intercalate "\n" pgm, T.intercalate "\n" exportedDefs)
  where allKinds       = Set.toList kindInfo

        -- Below can simply be defined as: nub (sort (G.universeBi asgnsSeq))
        -- Alas, it turns out this is really expensive when we have nested lambdas, so we do an explicit walk
        allTopOps = Set.toList $ F.foldl' (\sofar (_, SBVApp o _) -> Set.insert o sofar) Set.empty asgnsSeq

        hasInteger     = KUnbounded `Set.member` kindInfo
        hasArrays      = not (null [() | KArray{}     <- allKinds])
        hasUFs         = not (null uis && null tbls)
        hasNonBVArrays = not (null [() | KArray k1 k2 <- allKinds, not (isBounded k1 && isBounded k2)])
        hasReal        = KReal      `Set.member` kindInfo
        hasFP          =  not (null [() | KFP{} <- allKinds])
                       || KFloat     `Set.member` kindInfo
                       || KDouble    `Set.member` kindInfo
        hasString      = KString     `Set.member` kindInfo
        hasRegExp      = (not . null) [() | (_ :: RegExOp) <- G.universeBi allTopOps]
        hasChar        = KChar      `Set.member` kindInfo
        hasRounding    = any isRoundingMode allKinds
        hasBVs         = not (null [() | KBounded{} <- allKinds])
        adtsNoRM       = [(s, ps, cs) | k@(KADT s ps cs) <- allKinds, not (isRoundingMode k)]
        tupleArities   = findTupleArities kindInfo
        hasOverflows   = (not . null) [() | (_ :: OvOp) <- G.universeBi allTopOps]
        hasQuantBools  = (not . null) [() | QuantifiedBool{} <- G.universeBi allTopOps]
        hasList        = any isList kindInfo
        hasSets        = any isSet kindInfo
        hasTuples      = not . null $ tupleArities
        hasRational    = any isRational kindInfo
        hasADTs        = not . null $ adtsNoRM
        solverCaps     = capabilities (solver cfg)

        needsQuantifiers = hasQuants curProgInfo
        needsSpecialRels = not (null (progSpecialRels curProgInfo) && null (progTransClosures curProgInfo))

        -- Is there a reason why we can't handle this problem?
        -- NB. There's probably a lot more checking we can do here, but this is a start:
        doesntHandle = listToMaybe [nope w | (w, have, need) <- checks, need && not (have solverCaps)]
           where checks = [ ("data types",             supportsDataTypes,          hasTuples || hasADTs)
                          , ("set operations",         supportsSets,               hasSets)
                          , ("bit vectors",            supportsBitVectors,         hasBVs)
                          , ("special relations",      supportsSpecialRels,        needsSpecialRels)
                          , ("needs quantifiers",      supportsQuantifiers,        needsQuantifiers)
                          , ("unbounded integers",     supportsUnboundedInts,      hasInteger)
                          , ("algebraic reals",        supportsReals,              hasReal)
                          , ("floating-point numbers", supportsIEEE754,            hasFP)
                          , ("has data-types/sorts",   supportsADTs,               not (null adtsNoRM))
                          ]

                 nope w = [ "***     Given problem requires support for " <> T.pack w
                          , "***     But the chosen solver (" <> showText (name (solver cfg)) <> ") doesn't support this feature."
                          ]

        -- Some cases require all, some require none.
        setAll reason = [logicString cfg Logic_ALL <> " ; "  <> T.pack reason <> ", using catch-all."]

        explicitLogics = [l | SetLogic l <- solverSetOptions cfg]

        -- Determining the logic is surprisingly tricky!
        logic :: [Text]
        logic
           -- user told us what to do: so just take it:
           | Just l <- case explicitLogics of
                         []  -> Nothing
                         [l] -> Just l
                         ls  -> error $ T.unpack $ T.unlines [ ""
                                                             , "*** Only one setOption call to 'setLogic' is allowed, found: " <> showText (length ls)
                                                             , "***  " <> T.unwords (map showText ls)
                                                             ]
           = case l of
               Logic_NONE -> ["; NB. Not setting the logic per user request of Logic_NONE"]
               _          -> [logicString cfg l <> " ; NB. User specified."]

           -- There's a reason why we can't handle this problem:
           | Just cantDo <- doesntHandle
           = let msg = T.unlines $   [ ""
                                 , "*** SBV is unable to choose a proper solver configuration:"
                                 , "***"
                                 ]
                             <> cantDo
                             <> [ "***"
                                , "*** Please report this as a feature request, either for SBV or the backend solver."
                                ]
             in error $ T.unpack msg

           -- Otherwise, we try to determine the most suitable logic.
           -- NB. This isn't really fool proof!

           -- we never set QF_S (ALL seems to work better in all cases)

           | needsSpecialRels      = ["; has special relations, no logic set."]

           -- Things that require ALL
           | hasInteger            = setAll "has unbounded values"
           | hasRational           = setAll "has rational values"
           | hasReal               = setAll "has algebraic reals"
           | hasADTs               = setAll "has user-defined data-types"
           | hasNonBVArrays        = setAll "has non-bitvector arrays"
           | hasTuples             = setAll "has tuples"
           | hasSets               = setAll "has sets"
           | hasList               = setAll "has lists"
           | hasChar               = setAll "has chars"
           | hasString             = setAll "has strings"
           | hasRegExp             = setAll "has regular expressions"
           | hasOverflows          = setAll "has overflow checks"
           | hasQuantBools         = setAll "has quantified booleans"

           -- A user query can introduce new sorts and functions after setup.
           | QueryExternal <- ctx = [logicString cfg Logic_ALL <> " ; external query, using all logics."]

           -- Quantifier-free logics can exclude define-fun-rec and define-funs-rec.
           | hasRecursiveDefs     = [logicString cfg Logic_ALL]

           | hasFP || hasRounding
           = if needsQuantifiers || hasArrays || hasUFs
             then [logicString cfg Logic_ALL]
             else [logicString cfg (if hasBVs then QF_FPBV else QF_FP)]

           | supportsBitVectors solverCaps = [logicString cfg picked]
           | True = [logicString cfg Logic_ALL]
          where picked
                  | needsQuantifiers = Logic_ALL
                  | True             = case (hasArrays, hasUFs) of
                                         (False, False) -> QF_BV
                                         (False, True)  -> QF_UFBV
                                         (True,  False) -> QF_ABV
                                         (True,  True)  -> QF_AUFBV

        -- SBV always requires the production of models!
        getModels :: [Text]
        getModels   = "(set-option :produce-models true)"
                    : concat [map T.pack flattenConfig | any needsFlattening kindInfo, Just flattenConfig <- [supportsFlattenedModels solverCaps]]

        -- process all other settings we're given. If an option cannot be repeated, we only take the last one.
        userSettings = filter (not . T.null) $ map (setSMTOption cfg) $ filter (not . isLogic) $ foldr comb [] $ solverSetOptions cfg
           where -- Logic is already processed, so drop it:
                 isLogic SetLogic{} = True
                 isLogic _          = False

                 -- SBV sets diagnostic-output channel on some solvers. If the user also gives it, let's just
                 -- take it by only taking the last one
                 isDiagOutput DiagnosticOutputChannel{} = True
                 isDiagOutput _                         = False

                 comb o rest
                   | isDiagOutput o && any isDiagOutput rest =     rest
                   | True                                    = o : rest

        settings =  userSettings        -- NB. Make sure this comes first!
                 <> getModels
                 <> logic

        (inputs, trackerVars)
            = case allInputs of
                ResultTopInps ists -> ists
                ResultLamInps ps   -> error $ unlines [ ""
                                                      , "*** Data.SBV.smtLib2: Unexpected lambda inputs in conversion"
                                                      , "***"
                                                      , "*** Saw: " ++ show ps
                                                      ]

        (auxiliaries, scaled)
          | hasRational, QuerySingleCheck <- ctx, null explicitLogics
          , not needsQuantifiers, null trackerVars, null uis, null defs, null tbls
          , not (any (\(soft, _, _) -> soft) cstrs)
          = scaleRationals (name (solver cfg)) (map getSV inputs) consts asgns
          | True = ([], M.empty)

        declInput (getSV -> s)
          | Just value <- M.lookup s scaled = defineFun cfg (s, value) (userName s)
          | True = declareFun s (SBVType [kindOf s]) (userName s)

        pgm  =  map (T.pack . ("; " <>)) comments
             <> settings
             <> [ "; --- tuples ---" ]
             <> concatMap declTuple tupleArities
             <> [ "; --- sums ---" ]
             <> (if containsRationals kindInfo then declRationals else [])
             <> [ "; --- ADTs  --- " | not (null adtsNoRM)]
             <> declADT adtsNoRM
             <> declValidity TryIntegerFirst curProgInfo
             <> [ "; --- literal constants ---" ]
             <> concatMap (declConst cfg) consts
             <> [ "; --- top level inputs ---"]
             <> auxiliaries
             <> concatMap declInput inputs
             <> [ "; --- optimization tracker variables ---" | not (null trackerVars) ]
             <> concat [declareFun s (SBVType [kindOf s]) (Just ("tracks " <> getUserName var)) | var <- trackerVars, let s = getSV var]
             <> [ "; --- constant tables ---" ]
             <> concatMap (uncurry (:) . mkTable) constTables
             <> [ "; --- non-constant tables ---" ]
             <> map nonConstTable nonConstTables
             <> [ "; --- uninterpreted constants ---" ]
             <> concatMap (declUI curProgInfo) uis
             <> [ "; --- user defined functions ---"]
             <> userDefs
             <> [ "; --- assignments ---" ]
             <> declDefs curProgInfo cfg tableMap scaled consts asgns
             <> [ "; --- delayedEqualities ---" ]
             <> delayedEqualities
             <> [ "; --- formula ---" ]
             <> finalAssert

        (hasRecursiveDefs, userDefs) = declUserFuns defs

        exportedDefs
          | null userDefs
          = ["; No calls to 'smtFunction' found."]
          | True
          = "; Automatically generated by SBV. Do not modify!" : userDefs


        (tableMap, constTables, nonConstTables) = constructTables consts tbls

        -- Symbolic entries refer to assignments above. Both internal queries
        -- (e.g. safe) and user queries can pop frames and restore tables by
        -- name. Only a single check can use anonymous assertions.
        delayedEqualities
          | QuerySingleCheck <- ctx = ["(assert " <> s <> ")" | (_, es) <- nonConstTables, s <- es]
          | True                    = concatMap (snd . mkTable) nonConstTables

        finalAssert
          | noConstraints = []
          | True          =    map (\(attr, v) -> smtAssert cfg False attr (mkLiteral v)) hardAsserts
                            <> map (\(attr, v) -> smtAssert cfg True  attr (mkLiteral v)) softAsserts
          where mkLiteral (Left  v) =            cvtSV v
                mkLiteral (Right v) = "(not " <> cvtSV v <> ")"

                (noConstraints, assertions) = finalAssertions

                hardAsserts, softAsserts :: [([(String, String)], Either SV SV)]
                hardAsserts = [(attr, v) | (False, attr, v) <- assertions]
                softAsserts = [(attr, v) | (True,  attr, v) <- assertions]

        finalAssertions :: (Bool, [(Bool, [(String, String)], Either SV SV)])  -- If Left: positive, Right: negative
        finalAssertions
           | null finals = (True,  [(False, [], Left trueSV)])
           | True        = (False, finals)

           where finals  = cstrs' ++ maybe [] (\r -> [(False, [], r)]) mbO

                 cstrs' =  [(isSoft, attrs, c') | (isSoft, attrs, c) <- F.toList cstrs, Just c' <- [pos c]]

                 mbO | isSat = pos out
                     | True  = neg out

                 neg s
                  | s == falseSV = Nothing
                  | s == trueSV  = Just $ Left falseSV
                  | True         = Just $ Right s

                 pos s
                  | s == trueSV  = Nothing
                  | s == falseSV = Just $ Left falseSV
                  | True         = Just $ Left s

        asgns = F.toList asgnsSeq

        userNameMap = M.fromList $ map (\nSymVar -> (getSV nSymVar, getUserName' nSymVar)) inputs
        userName s = case M.lookup s userNameMap of
                        Just u  | show s /= u -> Just $ "tracks user variable " <> showText u
                        _                     -> Nothing

-- | Declare ADTs
declADT :: [(String, [(String, Kind)], [(String, [Kind])])] -> [Text]
declADT = concatMap declGroup . DG.stronglyConnComp . map mkNode
  where -- Only constructor fields determine declaration order. For example,
        -- T may have a field of type Maybe T, but the declaration of Maybe
        -- is independent of T even when Maybe T is its first use.
        mkNode adt@(n, _, cstrs) = (adt, n, [s | (_, fs) <- cstrs, f <- fs, KApp s _ <- expandKinds f])

        declGroup (DG.AcyclicSCC d )  = singleADT d
        declGroup (DG.CyclicSCC  ds)
            = case ds of
                []  -> error "Data.SBV.declADT: Impossible happened: an empty cyclic group was returned!"
                [d] -> singleADT d
                _   -> multiADT ds

        parParens :: [(String, Kind)] -> (Text, Text)
        parParens [] = ("", "")
        parParens ps = (" (par (" <> T.unwords (map (T.pack . fst) ps) <> ")", ")")

        mkC (nm, []) = T.pack nm
        mkC (nm, ts) = T.pack nm <> " " <> T.unwords ['(' `T.cons` mkF (nm <> "_" <> show i) t <> ")" | (i, t) <- zip [(1::Int)..] ts]
          where mkF a t  = "get" <> T.pack a <> " " <> smtType t

        singleADT :: (String, [(String, Kind)], [(String, [Kind])]) -> [Text]
        singleADT (tName, [], []) = ["(declare-sort " <> T.pack tName <> " 0) ; N.B. Uninterpreted sort."]
        singleADT (tName, pks, cstrs) = ("; User defined ADT: " <> T.pack tName) : decl
          where decl =  ("(declare-datatype " <> T.pack tName <> parOpen <> " (")
                     :  ["    (" <> mkC c <> ")" | c <- cstrs]
                     <> ["))" <> parClose]

                (parOpen, parClose) = parParens pks

        multiADT :: [(String, [(String, Kind)], [(String, [Kind])])] -> [Text]
        multiADT adts = ("; User defined mutually-recursive ADTs: " <> T.intercalate ", " (map (\(a, _, _) -> T.pack a) adts)) : decl
          where decl = ("(declare-datatypes (" <> typeDecls <> ") (")
                     : concatMap adtBody adts
                    <> ["))"]

                typeDecls = T.unwords ['(' `T.cons` T.pack name <> " " <> showText (length pks) <> ")" | (name, pks, _) <- adts]

                adtBody (_, pks, cstrs) = body
                  where (parOpen, parClose) = parParens pks
                        body =  ("    " <> parOpen <> " (")
                             :  ["        (" <> mkC c <> ")" | c <- cstrs]
                             <> ["     )" <> parClose]

-- | A prefix encoding of SBV kinds. SMT sorts alone cannot distinguish
-- Rational from Real. Include arities so nested type
-- arguments and tuples have unambiguous boundaries.
validityName :: Kind -> Text
validityName = binder . ("valid." <>) . encode . byName
  where encode (KApp n as)    = "A" <> showText (length n) <> "." <> T.pack n <> args as
        encode (KTuple ks)    = "T" <> args ks
        encode (KList a)      = "L" <> encode a
        encode (KSet a)       = "S" <> encode a
        encode (KArray i a)   = "M" <> encode i <> encode a
        encode (KBounded b w) = (if b then "I" else "W") <> showText w <> "."
        encode (KFP e m)      = "F" <> showText e <> "." <> showText m <> "."
        encode KBool          = "b"
        encode KUnbounded     = "i"
        encode KReal          = "r"
        encode KRational      = "q"
        encode KChar          = "c"
        encode KString        = "s"
        encode KFloat         = "f"
        encode KDouble        = "d"
        encode k              = error $ "Data.SBV: Expected a concrete type in validityName, got " ++ show k

        args ks = showText (length ks) <> "." <> T.concat (map encode ks)

data RationalCheck = CheckRational | TryIntegerFirst

-- | Sort by calls between concrete instances, not by the declaration
-- graph. A recursive type can call a different instance that calls itself.
-- In a query, references outside this batch have already been defined.
declValidity :: RationalCheck -> ProgInfo -> [Text]
declValidity check p = map emit $ DG.stronglyConnComp
    [(definition k env, k, deps) | (k, (env, deps)) <- M.toList (progValidity p)]
  where v = binder "value"

        definition k@(KApp n args) env =
           (validityName k <> " ((" <> v <> " " <> smtType k <> ")) Bool",
            conjunction (restrictionsIn env (Just check) v (resolveADT env n args)))
        definition k _ = error $ "Data.SBV: Invalid predicate instance " ++ show k

        -- Use define-fun-rec even for a single instance that only calls
        -- other instances. With define-fun, Z3 expands these as macros
        -- inside recursive definitions, blowing up on nested Stable types.
        emit group = case DG.flattenSCC group of
           [(sig, body)] -> "(define-fun-rec " <> sig <> " " <> body <> ")"
           ds            -> "(define-funs-rec (" <> T.unwords ["(" <> sig <> ")" | (sig, _) <- ds]
                         <> ") (" <> T.unwords (map snd ds) <> "))"

conjunction :: [Text] -> Text
conjunction []  = "true"
conjunction [r] = r
conjunction rs  = "(and " <> T.unwords rs <> ")"

-- | Declare tuple datatypes
--
-- eg:
--
-- @
-- (declare-datatypes ((SBVTuple2 2)) ((par (T1 T2)
--                                     ((mkSBVTuple2 (proj_1_SBVTuple2 T1)
--                                                   (proj_2_SBVTuple2 T2))))))
-- @
declTuple :: Int -> [Text]
declTuple arity
  | arity == 0 = ["(declare-datatypes ((SBVTuple0 0)) (((mkSBVTuple0))))"]
  | arity == 1 = error "Data.SBV.declTuple: Unexpected one-tuple"
  | True       =    (l1 <> "(par (" <> T.unwords [param i | i <- [1..arity]] <> ")")
                 :  [pre i <> proj i <> post i    | i <- [1..arity]]
  where l1     = "(declare-datatypes ((SBVTuple" <> showText arity <> " " <> showText arity <> ")) ("
        l2     = T.replicate (T.length l1) " " <> "((mkSBVTuple" <> showText arity <> " "
        tab    = T.replicate (T.length l2) " "

        pre 1  = l2
        pre _  = tab

        proj i = "(proj_" <> showText i <> "_SBVTuple" <> showText arity <> " " <> param i <> ")"

        post i = if i == arity then ")))))" else ""

        param i = "T" <> showText i

-- | Find the set of tuple sizes to declare, eg (2-tuple, 5-tuple).
-- NB. We do *not* need to recursively go into list/tuple kinds here,
-- because register-kind function automatically registers all subcomponent
-- kinds, thus everything we need is available at the top-level.
findTupleArities :: Set Kind -> [Int]
findTupleArities ks = Set.toAscList
                    $ Set.map length
                    $ Set.fromList [ tupKs | KTuple tupKs <- Set.toList ks ]

-- | Is @Rational@ being used?
containsRationals :: Set Kind -> Bool
containsRationals = not . Set.null . Set.filter isRational

-- Rationals are reals for the solver, so that equal rationals are the very same value. A real stands for
-- a rational if it is the ratio of two integers, and we require this whenever we introduce a rational, see 'kindRestrictions'.
declRationals :: [Text]
declRationals = [ "(define-fun sbv.rat.isRational ((x Real)) Bool"
                , "   (exists ((n Int) (d Int)) (and (< 0 d) (= (* x (to_real d)) (to_real n))))"
                , ")"
                ]

-- | Emit assertions the same way during setup and in a query.
smtAssert :: SMTConfig -> Bool -> [(String, String)] -> Text -> Text
smtAssert cfg isSoft attrs expr
  | isSoft, not (supportsOptimization (capabilities (solver cfg)))
  = error $ "Data.SBV: " ++ show (name (solver cfg)) ++ " does not support soft constraints."
  | True
  = (if isSoft then "(assert-soft " else "(assert ") <> addAnnotations attrs expr <> ")"

-- | Only the bindings of SBV nodes can be scoped inside a get-value.
-- Keep this distinction at the point where we decide what to emit.
data IncCommand = Binding (SV, Text) (Maybe Text)
                | DeclareTypes [Kind] Text
                | Command String Text

-- | Render an incremental command for ordinary submission.
renderInc :: SMTConfig -> IncCommand -> [Text]
renderInc cfg (Binding b c)      = defineFun cfg b c
renderInc _   (DeclareTypes _ t) = [t]
renderInc _   (Command _ t)      = [t]

-- | Convert in a query context.
-- NB. We do not store everything in @newKs@ below, but only what we need
-- to do as an extra in the incremental context. See `Data.SBV.Core.Symbolic.registerKind`
-- for a list of what we include, in case something doesn't show up
-- and you need it!
cvtInc :: SMTLibIncConverter [IncCommand]
cvtInc curProgInfo inps newKs (allConsts, consts) tbls uis defs (SBVPgm asgnsSeq) cstrs cfg =
               map (DeclareTypes newKinds) typeCommands
            <> concatMap (constantBinding cfg bind) consts
            <> map (Command "a new input") (concatMap declInp inps)
            <> map (Command "a new lookup table") tableDecls
            <> [Command ("declaring " ++ nm) t | ui@(nm, _) <- uis, t <- declUI curProgInfo ui]
            <> map (Command ("defining " ++ intercalate ", " (map fst defs))) (concatMap T.lines userDefs)
            <> expressionBindings binding curProgInfo cfg tableMap M.empty knownConsts (F.toList asgnsSeq)
            <> map (Command "initializing a lookup table") (concat tableAssigns)
            <> [Command "a new assertion" (smtAssert cfg isSoft attr (cvtSV v)) | (isSoft, attr, v) <- F.toList cstrs]
  where newKinds = Set.toList newKs

        -- SMT-LIB requires ground, quantifier-free terms in get-value.
        -- Keep binders in named definitions, outside a local read.
        bind b c = [Binding b c]
        binding (SBVApp (ArrayInit (Right _)) _) = global "an array lambda"
        binding (SBVApp QuantifiedBool{} _)      = global "a quantified formula"
        binding _                                = bind
        global why b c = map (Command why) (defineFun cfg b c)

        -- Tuples and rationals precede ADTs that may use them.
        typeCommands = settings
                    <> concatMap declTuple (findTupleArities newKs)
                    <> (if containsRationals newKs then declRationals else [])
                    <> declADT [(s, pks, cs) | k@(KADT s pks cs) <- newKinds, not (isRoundingMode k)]
                    -- The integer shortcut times out in the staged ADT.Param.queryE on Z3.
                    <> declValidity CheckRational curProgInfo

        (_, userDefs) = declUserFuns defs

        -- Earlier constants can reappear in a polynomial in this batch.
        knownConsts = [(s, c) | (c, s) <- M.toList allConsts]

        declInp (getSV -> s) = declareFun s (SBVType [kindOf s]) Nothing

        (tableMap, allTables) = (tm, ct <> nct)
            where (tm, ct, nct) = constructTables consts tbls

        (tableDecls, tableAssigns) = unzip $ map mkTable allTables

        -- If we need flattening in models, do emit the required lines if preset
        settings
          | any needsFlattening newKinds
          = concat (catMaybes [map T.pack <$> supportsFlattenedModels solverCaps])
          | True
          = []
          where solverCaps = capabilities (solver cfg)

-- | Recover only the assertions emitted by 'defineFun' for constants
-- and assignments. Never replay assertions supplied by the user.
definitionAssertions :: SMTConfig -> ProgInfo -> [(SV, CV)] -> [((Int, Kind, Kind), [SV])] -> SBVPgm -> [Text]
definitionAssertions cfg info consts tbls (SBVPgm asgns) =
    filter ("(assert " `T.isPrefixOf`) $ concatMap (declConst cfg) consts
                                     ++ declDefs info cfg tableMap M.empty consts (F.toList asgns)
  where (tableMap, _, _) = constructTables consts tbls

declDefs :: ProgInfo -> SMTConfig -> TableMap -> M.Map SV Text -> [(SV, CV)] -> [(SV, SBVExpr)] -> [Text]
declDefs info cfg = expressionBindings (const (defineFun cfg)) info cfg

expressionBindings :: (SBVExpr -> (SV, Text) -> Maybe Text -> [a])
                   -> ProgInfo -> SMTConfig -> TableMap -> M.Map SV Text -> [(SV, CV)] -> [(SV, SBVExpr)] -> [a]
expressionBindings emit info cfg tableMap scaled consts assignments = concatMap decl assignments
  where convert = cvtExp cfg info tableMap consts assignments
        decl (s, e@(SBVApp (Label m) [v])) = emit e (s, cvtSV v) (Just $ T.pack m)
        decl (s, e)                        = emit e (s, M.findWithDefault (convert e) s scaled) Nothing
{-# INLINE expressionBindings #-}

-- A line break ends an SMT-LIB comment and can turn the rest of a label
-- or name into commands. Keep the original name for model lookup.
trailingComment :: Maybe Text -> Text
trailingComment = maybe "" ((" ; " <>) . T.map printable)
  where printable c | isPrint c = c
                    | True      = ' '

defineFun :: SMTConfig -> (SV, Text) -> Maybe Text -> [Text]
defineFun cfg (s, def) mbComment
   | hasDefFun = ["(define-fun "  <> varT <> " " <> def <> ")" <> cmnt]
   | True      = [ "(declare-fun " <> varT <> ")" <> cmnt
                 , "(assert (= " <> var <> " " <> def <> "))"
                 ]
  where var  = showText s
        varT = var <> " " <> svFunType [] s
        cmnt = trailingComment mbComment

        hasDefFun = supportsDefineFun $ capabilities (solver cfg)

-- Declare constants. NB. We don't declare true/false; but just inline those as necessary
declConst :: SMTConfig -> (SV, CV) -> [Text]
declConst cfg = constantBinding cfg (defineFun cfg)

constantBinding :: SMTConfig -> ((SV, Text) -> Maybe Text -> [a]) -> (SV, CV) -> [a]
constantBinding cfg emit (s, c)
  | s == falseSV || s == trueSV
  = []
  | True
  = emit (s, cvToSMTLibWith (solverRoundingMode cfg) c) Nothing
{-# INLINE constantBinding #-}

-- Make a function equality of nm against the internal function fun
mkRelEq :: Text -> (Text, Text) -> Kind -> Text
mkRelEq nm (fun, order) ak = res
   where x   = binder "x"
         y   = binder "y"
         lhs = "(" <> nm <> " " <> x <> " " <> y <> ")"
         rhs = "((_ " <> fun <> " " <> order <> ") " <> x <> " " <> y <> ")"
         tk  = smtType ak
         res = "(forall ((" <> x <> " " <> tk <> ") (" <> y <> " " <> tk <> ")) (= " <> lhs <> " " <> rhs <> "))"

-- | The name of a variable we bind in a formula we generate. These formulas also mention names the user picked,
-- so the bound names must be ones no user can pick: Otherwise the binder captures the name. We put them
-- under the prefix SBV reserves for itself.
binder :: Text -> Text
binder nm = "|" <> T.pack (sbvName (T.unpack nm)) <> "|"

declUI :: ProgInfo -> (String, (Bool, Maybe [String], SBVType)) -> [Text]
declUI ProgInfo{progTransClosures} (i, (_, _, t)) = declareName (T.pack i) t Nothing <> declClosure
  where declClosure | Just external <- lookup i progTransClosures
                    =  declareName (T.pack external) t Nothing
                    <> closureAxiom i external t
                    | True
                    = []

-- | The assertion that ties a transitive closure to the relation it is the closure of
closureAxiom :: String -> String -> SBVType -> [Text]
closureAxiom i external t = ["(assert " <> mkRelEq (T.pack external) ("transitive-closure", T.pack i) argKind <> ")"]
  where argKind = case t of
                    SBVType [ka, _, KBool] -> ka
                    _                      -> error $ "declUI: Unexpected type for name: " <> show (i, t)

-- | The assertions we make when we declare inputs and uninterpreted functions: The restrictions on the values they
-- can take, and the definitions of transitive closures. These are assertions like any other for the solver, so they are lost when
-- the assertion frame they were made in is popped, or when the assertions are reset, while the declarations
-- themselves survive. This function reproduces them, so they can be put back.
declAssertions :: ProgInfo -> [SV] -> [(String, (Bool, Maybe [String], SBVType))] -> [Text]
declAssertions ProgInfo{progTransClosures} svs uis = concatMap inp svs <> concatMap ui uis
  where inp sv = nameRestrictions (showText sv) (SBVType [kindOf sv])

        ui (i, (_, _, t)) = nameRestrictions (T.pack i) t <> closure
          where closure | Just external <- lookup i progTransClosures = nameRestrictions (T.pack external) t <> closureAxiom i external t
                        | True                                        = []

-- | Use the same dependency groups to detect recursion for logic selection
-- and to emit definitions in dependency order.
declUserFuns :: [(String, (SMTDef, SBVType))] -> (Bool, [Text])
declUserFuns ds = (any isRecursive sorted, map declGroup sorted)
  where mkNode d = (d, fst d, getDeps d)

        getDeps (_, (SMTDef _ d _ _, _)) = d

        mkDecl Nothing  rt = "() " <> rt
        mkDecl (Just p) rt = p <> " " <> rt

        sorted = DG.stronglyConnComp (map mkNode ds)

        isRecursive DG.AcyclicSCC{} = False
        isRecursive DG.CyclicSCC{}  = True

        declGroup (DG.AcyclicSCC b)  = declUserDef False b
        declGroup (DG.CyclicSCC  bs) = case bs of
                                         []  -> error "Data.SBV.declFuns: Impossible happened: an empty cyclic group was returned!"
                                         [x] -> declUserDef True x
                                         xs  -> declUserDefMulti xs

        declUserDef isRec (nm, (SMTDef fk deps param body, ty)) =
          "; " <> T.pack nm <> " :: " <> showText ty <> recursive <> frees <> "\n" <> s
           where (recursive, definer) | isRec = (" [Recursive]", "define-fun-rec")
                                      | True  = ("",             "define-fun")

                 otherDeps = filter (/= nm) deps
                 frees | null otherDeps = ""
                       | True           = " [Refers to: " <> T.intercalate ", " (map T.pack otherDeps) <> "]"

                 decl = mkDecl param (smtType fk)

                 s = "(" <> definer <> " " <> T.pack nm <> " " <> decl <> "\n" <> body 2 <> ")"

        -- declare a bunch of mutually-recursive functions
        declUserDefMulti bs = render $ map collect bs
          where collect (nm, (SMTDef fk deps param body, ty)) = (deps, nm, ty, "(" <> T.pack nm <> " " <> decl <> ")", body 3)
                  where decl = mkDecl param (smtType fk)

                render defs = T.intercalate "\n" $
                                  [ "; " <> T.intercalate ", " [T.pack n <> " :: " <> showText ty | (_, n, ty, _, _) <- defs]
                                  , "(define-funs-rec"
                                  ]
                               <> [ open i <> param d <> close1 i | (i, d) <- zip [1..] defs]
                               <> [ open i <> dump  d <> close2 i | (i, d) <- zip [1..] defs]
                     where open 1 = "  ("
                           open _ = "   "

                           param (_deps, _nm, _ty, p, _body) = p

                           dump (deps, nm, ty, _, body) = "; Definition of: " <> T.pack nm <> " :: " <> showText ty <> ". [Refers to: " <> T.intercalate ", " (map T.pack deps) <> "]"
                                                        <> "\n" <> body

                           ld = length defs

                           close1 n = if n == ld then ")"  else ""
                           close2 n = if n == ld then "))" else ""

-- | Keep both global and lambda-local tables separate from user symbols.
tableName :: Int -> Text
tableName i = T.pack (sbvHiddenName "table") <> showText i

-- | The assertion to restore after pop or reset-assertions.
tableInitializer :: Int -> Text
tableInitializer i = tableName i <> "_initializer"

mkTable :: (((Int, Kind, Kind), [SV]), [Text]) -> (Text, [Text])
mkTable (((i, ak, rk), _elts), is) = (decl, zipWith wrap [(0::Int)..] is <> setup)
  where t       = tableName i
        decl    = "(declare-fun " <> t <> " (" <> smtType ak <> ") " <> smtType rk <> ")"

        -- Arrange for initializers
        mkInit idx   = initializer <> "_" <> showText (idx :: Int)
        initializer  = tableInitializer i

        wrap index s = "(define-fun " <> mkInit index <> " () Bool " <> s <> ")"

        lis  = length is

        setup
          | lis == 0       = [ "(define-fun " <> initializer <> " () Bool true) ; no initialization needed"
                             ]
          | lis == 1       = [ "(define-fun " <> initializer <> " () Bool " <> mkInit 0 <> ")"
                             , "(assert " <> initializer <> ")"
                             ]
          | True           = [ "(define-fun " <> initializer <> " () Bool (and " <> T.unwords (map mkInit [0..lis - 1]) <> "))"
                             , "(assert " <> initializer <> ")"
                             ]
nonConstTable :: (((Int, Kind, Kind), [SV]), [Text]) -> Text
nonConstTable (((i, ak, rk), _elts), _) = decl
  where t    = tableName i
        decl = "(declare-fun " <> t <> " (" <> smtType ak <> ") " <> smtType rk <> ")"

constructTables :: [(SV, CV)] -> [((Int, Kind, Kind), [SV])]
                -> ( IM.IntMap Text                              -- table enumeration
                   , [(((Int, Kind, Kind), [SV]), [Text])]       -- constant tables
                   , [(((Int, Kind, Kind), [SV]), [Text])]       -- non-constant tables
                   )
constructTables consts tbls = (tableMap, constTables, nonConstTables)
 where allTables      = [(t, genTableData (map fst consts) t) | t <- tbls]
       constTables    = [(t, d) | (t, Left  d) <- allTables]
       nonConstTables = [(t, d) | (t, Right d) <- allTables]
       tableMap       = IM.fromList $ map grab allTables

       grab (((t, _, _), _), _) = (t, tableName t)

-- Left if all constants, Right if otherwise
genTableData :: [SV] -> ((Int, Kind, Kind), [SV]) -> Either [Text] [Text]
genTableData consts ((i, aknd, _), elts)
  | null post = Left  (map (mkEntry . snd) pre)
  | True      = Right (map (mkEntry . snd) (pre ++ post))
  where (pre, post) = partition fst (zipWith mkElt elts [(0::Int)..])
        t           = tableName i

        mkElt x k   = (isReady, (idx, cvtSV x))
          where idx = cvtCV (mkConstCV aknd k)
                isReady = x `Set.member` constsSet

        mkEntry (idx, v) = "(= (" <> t <> " " <> idx <> ") " <> v <> ")"

        constsSet = Set.fromList consts

svType :: SV -> Text
svType s = smtType (kindOf s)

svFunType :: [SV] -> SV -> Text
svFunType ss s = "(" <> T.unwords (map svType ss) <> ") " <> svType s

cvtType :: SBVType -> Text
cvtType (SBVType []) = error "SBV.SMT.SMTLib2.cvtType: internal: received an empty type!"
cvtType (SBVType xs) = "(" <> T.unwords (map smtType body) <> ") " <> smtType ret
  where (body, ret) = (init xs, last xs)

type TableMap = IM.IntMap Text

-- Present an SV, simply show
cvtSV :: SV -> Text
cvtSV = showText

cvtCV :: CV -> Text
cvtCV = cvToSMTLib

getTable :: TableMap -> Int -> Text
getTable m i
  | Just tn <- i `IM.lookup` m = tn
  | True                       = tableName i

-- The rational root theorem relies on rationality at every use. SBV
-- restricts declarations (including uninterpreted function results), guards
-- quantified variables, repairs unspecified accessor results, and ensures
-- conversions return rationals. Lambda parameters have no guard of their
-- own, but SBV supplies rational arguments to rational parameters.
-- Keep the extra condition inside the equality, even under negation.
cvtExp :: SMTConfig -> ProgInfo -> TableMap -> [(SV, CV)] -> [(SV, SBVExpr)] -> SBVExpr -> Text
cvtExp cfg info tableMap consts assignments = convert
  where root = rationalRoot consts assignments
        convert (SBVApp op [x,y])
          | isRational x, isRational y
          , op == Equal True || op == Equal False || op == NotEqual
          , Just (v, k) <- root x y
          = let kv = if k == 1 then cvtSV v else "(* " <> showText k <> ".0 " <> cvtSV v <> ")"
                eq = "(and (= " <> cvtSV x <> " " <> cvtSV y <> ") (is_int " <> kv <> "))"
            in if op == NotEqual then "(not " <> eq <> ")" else eq
        convert e = renderExp cfg info tableMap e

renderExp :: SMTConfig -> ProgInfo -> TableMap -> SBVExpr -> Text
renderExp cfg curProgInfo tableMap expr@(SBVApp _ arguments) = sh expr
  where caps        = capabilities (solver cfg)
        rm          = roundingMode cfg
        hasPB       = supportsPseudoBooleans caps
        hasDistinct = supportsDistinct       caps
        specialRels = progSpecialRels        curProgInfo

        bvOp     = all isBounded   arguments
        intOp    = any isUnbounded arguments
        realOp   = any (\a -> isReal a || isRational a) arguments   -- rationals are reals for the solver
        fpOp     = any (\a -> isDouble a || isFloat a || isFP a) arguments
        boolOp   = all isBoolean   arguments
        charOp   = any isChar      arguments
        stringOp   = any isString    arguments
        listOp   = any isList      arguments

        bad | intOp = error $ "SBV.SMTLib2: Unsupported operation on unbounded integers: " ++ show expr
            | True  = error $ "SBV.SMTLib2: Unsupported operation on real values: " ++ show expr

        ensureBVOrBool = bvOp || boolOp || bad
        ensureBV       = bvOp || bad

        addRM s = s <> " " <> solverRoundingMode cfg rm

        isZ3 = case name (solver cfg) of
                 Z3 -> True
                 _  -> False

        isCVC5 = case name (solver cfg) of
                   CVC5 -> True
                   _    -> False

        hd _ (a:_) = a
        hd w []    = error $ "Impossible: " ++ w ++ ": Received empty list of args!"

        -- lift a binary op
        lift2  o _ [x, y] = "(" <> o <> " " <> x <> " " <> y <> ")"
        lift2  o _ sbvs   = error $ "SBV.SMTLib2.sh.lift2: Unexpected arguments: " ++ show (o, sbvs)

        -- lift an arbitrary arity operator
        liftN o _ xs = "(" <> o <> " " <> T.unwords xs <> ")"

        -- lift a binary operation with rounding-mode added; used for floating-point arithmetic
        lift2WM o fo | fpOp = lift2 (addRM fo)
                     | True = lift2 o

        lift1FP o fo | fpOp = lift1 fo
                     | True = lift1 o

        liftAbs sgned args | fpOp        = lift1 "fp.abs" sgned args
                           | intOp       = lift1 "abs"    sgned args
                           | bvOp, sgned = mkAbs fArg "bvslt" "bvneg"
                           | bvOp        = fArg
                           | True        = mkAbs fArg "<"     "-"
          where fArg = hd "liftAbs" args
                mkAbs x cmp neg = "(ite " <> ltz <> " " <> nx <> " " <> x <> ")"
                  where ltz = "(" <> cmp <> " " <> x <> " " <> z <> ")"
                        nx  = "(" <> neg <> " " <> x <> ")"
                        z   = cvtCV (mkConstCV (kindOf (hd "liftAbs.arguments" arguments)) (0::Integer))

        lift2B bOp vOp
          | boolOp = lift2 bOp
          | True   = lift2 vOp

        lift1B bOp vOp
          | boolOp = lift1 bOp
          | True   = lift1 vOp

        eqBV  = lift2 "="
        neqBV = liftN "distinct"

        equal sgn sbvs
          | fpOp = lift2 "fp.eq" sgn sbvs
          | True = lift2 "="     sgn sbvs

        -- Do not use distinct on floats; because +0/-0, and NaNs mess
        -- up the meaning. Just go with regular equals.
        notEqual sgn sbvs
          | fpOp || not hasDistinct = liftP sbvs
          | True                    = liftN "distinct" sgn sbvs
          where liftP xs@[_, _] = "(not " <> equal sgn xs <> ")"
                liftP args      = "(and " <> T.unwords (walk args) <> ")"

                walk []     = []
                walk (e:es) = map (\e' -> liftP [e, e']) es <> walk es

        lift2S oU oS sgn = lift2 (if sgn then oS else oU) sgn
        liftNS oU oS sgn = liftN (if sgn then oS else oU) sgn

        lift2Cmp o fo | fpOp = lift2 fo
                      | True = lift2 o

        -- Compare characters as singleton strings. Z3 can leave native
        -- character comparisons unevaluated in a model.
        stringCmp swap o [a, b] = "(" <> o <> " " <> asString x <> " " <> asString y <> ")"
          where (x, y) = if swap then (b, a) else (a, b)
                asString v | charOp = "(seq.unit " <> v <> ")"
                           | True   = v
        stringCmp _ o sbvs = error $ "SBV.SMT.SMTLib2.sh.stringCmp: Unexpected arguments: " ++ show (o, sbvs)

        -- NB. Likewise for sequences
        seqCmp swap o [a, b]
          | KList{} <- kindOf (hd "seqCmp" arguments)
          = let (a1, a2) | swap = (b, a)
                         | True = (a, b)
            in "(" <> o <> " " <> a1 <> " " <> a2 <> ")"
        seqCmp _ o sbvs = error $ "SBV.SMT.SMTLib2.sh.seqCmp: Unexpected arguments: " ++ show (o, sbvs)

        lift1  o _ [x]    = "(" <> o <> " " <> x <> ")"
        lift1  o _ sbvs   = error $ "SBV.SMTLib2.sh.lift1: Unexpected arguments: " ++ show (o, sbvs)

        sh (SBVApp Ite [a, b, c]) = "(ite " <> cvtSV a <> " " <> cvtSV b <> " " <> cvtSV c <> ")"

        sh (SBVApp (LkUp (t, aKnd, _, l) i e) [])
          | needsUpper || hasSign i = "(ite " <> cond <> cvtSV e <> " " <> lkUp <> ")"
          | True                    = lkUp
          where unexpected = error $ "SBV.SMT.SMTLib2.cvtExp: Unexpected: " ++ show aKnd
                -- If the table covers all nonnegative indices, its length
                -- cannot be represented in the index type. For signed indices
                -- we still need to reject negative values.
                needsUpper = case aKnd of
                              KVar{}        -> unexpected
                              KBool         -> (2::Integer) > fromIntegral l
                              KBounded s n  -> (2::Integer)^(if s then n-1 else n) > fromIntegral l
                              KUnbounded    -> True
                              KApp _ _      -> unexpected
                              KADT _ _ _    -> unexpected
                              KReal         -> unexpected
                              KFloat        -> unexpected
                              KDouble       -> unexpected
                              KFP _ _       -> unexpected
                              KRational     -> unexpected
                              KChar         -> unexpected
                              KString       -> unexpected
                              KList _       -> unexpected
                              KSet  _       -> unexpected
                              KTuple _      -> unexpected
                              KArray  _ _   -> unexpected

                lkUp = "(" <> getTable tableMap t <> " " <> cvtSV i <> ")"

                cond
                 | not needsUpper = le0 <> " "
                 | hasSign i      = "(or " <> le0 <> " " <> gtl <> ") "
                 | True           = gtl <> " "

                (less, leq) = case aKnd of
                                KVar{}        -> error "SBV.SMT.SMTLib2.cvtExp: unexpected variable index"
                                KBool         -> error "SBV.SMT.SMTLib2.cvtExp: unexpected boolean valued index"
                                KBounded{}    -> if hasSign i then ("bvslt", "bvsle") else ("bvult", "bvule")
                                KUnbounded    -> ("<", "<=")
                                KReal         -> ("<", "<=")
                                KFloat        -> ("fp.lt", "fp.leq")
                                KDouble       -> ("fp.lt", "fp.leq")
                                KRational     -> ("<", "<=")
                                KFP{}         -> ("fp.lt", "fp.leq")
                                KChar         -> error "SBV.SMT.SMTLib2.cvtExp: unexpected string valued index"
                                KString       -> error "SBV.SMT.SMTLib2.cvtExp: unexpected string valued index"
                                KApp  s _     -> error $ "SBV.SMT.SMTLib2.cvtExp: unexpected ADT applied index: " ++ s
                                KADT  s _ _   -> error $ "SBV.SMT.SMTLib2.cvtExp: unexpected ADT valued index: " ++ s
                                KList k       -> error $ "SBV.SMT.SMTLib2.cvtExp: unexpected sequence valued index: " ++ show k
                                KSet  k       -> error $ "SBV.SMT.SMTLib2.cvtExp: unexpected set valued index: " ++ show k
                                KTuple k      -> error $ "SBV.SMT.SMTLib2.cvtExp: unexpected tuple valued index: " ++ show k
                                KArray  k1 k2 -> error $ "SBV.SMT.SMTLib2.cvtExp: unexpected array valued index: " ++ show (k1, k2)

                mkCnst = cvtCV . mkConstCV (kindOf i)
                le0  = "(" <> less <> " " <> cvtSV i <> " " <> mkCnst 0 <> ")"
                gtl  = "(" <> leq  <> " " <> mkCnst l <> " " <> cvtSV i <> ")"

        sh (SBVApp (KindCast f t) [a]) = handleKindCast cfg f t (cvtSV a)

        sh (SBVApp (ArrayInit (Left (f, t))) [a])         = "((as const (Array " <> smtType f <> " " <> smtType t <> ")) " <> cvtSV a <> ")"
        sh (SBVApp (ArrayInit (Right lambdaDef)) [])      = smtLambdaText lambdaDef
        sh (SBVApp ReadArray                    [a, i])    = "(select " <> cvtSV a <> " " <> cvtSV i <> ")"
        sh (SBVApp WriteArray                   [a, i, e]) = "(store "  <> cvtSV a <> " " <> cvtSV i <> " " <> cvtSV e <> ")"

        -- Code generation also renders the SMT text of defined functions.
        sh (SBVApp (CError nm _) args) = sh (SBVApp (Uninterpreted nm) args)
        sh (SBVApp (Uninterpreted nm) [])   = nm
        sh (SBVApp (Uninterpreted nm) args) = "(" <> nm <> " " <> T.unwords (map cvtSV args) <> ")"

        sh (SBVApp (ADTOp aop) args) = applyADT caps aop args

        sh (SBVApp (QuantifiedBool i) [])   = i
        sh (SBVApp (QuantifiedBool i) args) = error $ "SBV.SMT.SMTLib2.cvtExp: unexpected arguments to quantified boolean: " ++ show (T.unpack i, args)

        sh a@(SBVApp (SpecialRelOp k o) args)
          | not (null args)
          = error $ "SBV.SMT.SMTLib2.cvtExp: unexpected arguments to special op: " ++ show a
          | True
          = let order = case o `elemIndex` specialRels of
                          Just i -> i
                          Nothing -> error $ unlines [ "SBV.SMT.SMTLib2.cvtExp: Cannot find " ++ show o ++ " in the special-relations list."
                                                     , "Known relations: " ++ intercalate ", " (map show specialRels)
                                                     ]
                asrt nm fun = mkRelEq (T.pack nm) (T.pack fun, showText order) k
            in case o of
                 IsPartialOrder         nm -> asrt nm "partial-order"
                 IsLinearOrder          nm -> asrt nm "linear-order"
                 IsTreeOrder            nm -> asrt nm "tree-order"
                 IsPiecewiseLinearOrder nm -> asrt nm "piecewise-linear-order"

        sh (SBVApp (Divides n) [a]) = "((_ divisible " <> showText n <> ") " <> cvtSV a <> ")"

        sh (SBVApp (Extract i j) [a]) | ensureBV = "((_ extract " <> showText i <> " " <> showText j <> ") " <> cvtSV a <> ")"

        sh (SBVApp (Rol i) [a])
           | bvOp  = rot "rotate_left"  i a
           | True  = bad

        sh (SBVApp (Ror i) [a])
           | bvOp  = rot  "rotate_right" i a
           | True  = bad

        sh (SBVApp Shl [a, i])
           | bvOp   = shft "bvshl"  "bvshl" a i
           | True   = bad

        sh (SBVApp Shr [a, i])
           | bvOp  = shft "bvlshr" "bvashr" a i
           | True  = bad

        sh (SBVApp (ZeroExtend i) [a])
          | bvOp = "((_ zero_extend " <> showText i <> ") " <> cvtSV a <> ")"
          | True = bad

        sh (SBVApp (SignExtend i) [a])
          | bvOp = "((_ sign_extend " <> showText i <> ") " <> cvtSV a <> ")"
          | True = bad

        sh (SBVApp op args)
          | Just f <- lookup op smtBVOpTable, ensureBVOrBool
          = f (any hasSign args) (map cvtSV args)
          where -- The first 4 operators below do make sense for Integer's in Haskell, but there's
                -- no obvious counterpart for them in the SMTLib translation.
                -- TODO: provide support for these.
                smtBVOpTable = [ (And,  lift2B "and" "bvand")
                               , (Or,   lift2B "or"  "bvor")
                               , (XOr,  lift2B "xor" "bvxor")
                               , (Not,  lift1B "not" "bvnot")
                               , (Join, lift2 "concat")
                               ]

        sh (SBVApp (Label _) [a]) = cvtSV a  -- This won't be reached; but just in case!

        sh (SBVApp (IEEEFP (FP_Cast kFrom kTo m)) args) = handleFPCast kFrom kTo (cvtSV m) (T.unwords (map cvtSV args))
        sh (SBVApp (IEEEFP w                    ) args) = "(" <> showText w <> " " <> T.unwords (map cvtSV args) <> ")"

        -- Some non-linear operators are supported by z3/CVC5 specifically, so do the custom translation Otherwise
        -- we pass them along.
        sh (SBVApp (NonLinear NR_Sqrt) [a])    | isZ3   = "(^ "    <> cvtSV a <> " 0.5)"
                                               | isCVC5 = "(sqrt " <> cvtSV a <>     ")"

        sh (SBVApp (NonLinear NR_Pow)  [a, b]) | isZ3 || isCVC5  = "(^  " <> cvtSV a <> " " <> cvtSV b <> ")"

        sh (SBVApp (NonLinear w) [])   =        T.pack (showNROp (name (solver cfg)) w)
        sh (SBVApp (NonLinear w) args) = "(" <> T.pack (showNROp (name (solver cfg)) w) <> " " <> T.unwords (map cvtSV args) <> ")"

        sh (SBVApp (PseudoBoolean pb) args)
          | hasPB = handlePB pb args'
          | True  = reducePB pb args'
          where args' = map cvtSV args

        sh (SBVApp (OverflowOp op) args) = "(" <> showText op <> " " <> T.unwords (map cvtSV args) <> ")"

        sh (SBVApp (StrOp StrToCode)   [c])  = "(str.to_code (seq.unit " <> cvtSV c <> "))"
        sh (SBVApp (StrOp StrFromCode) [i])  = "(seq.nth (str.from_code " <> cvtSV i <> ") 0)"

        -- Note the unfortunate reversal in StrInRe..
        sh (SBVApp (StrOp (StrInRe r)) args) = "(str.in_re " <> T.unwords (map cvtSV args) <> " " <> regExpToSMTString r <> ")"
        sh (SBVApp (StrOp op)          args) = "(" <> showText op <> " " <> T.unwords (map cvtSV args) <> ")"

        sh (SBVApp (RegExOp o@RegExEq{})  []) = showText o
        sh (SBVApp (RegExOp o@RegExNEq{}) []) = showText o

        sh (SBVApp (SeqOp op) args) = case op of
                                          SeqNth ek -> validResult ek res
                                          _         -> res
          where res = "(" <> showText op <> " " <> T.unwords (map cvtSV args) <> ")"

        sh (SBVApp (SetOp SetEqual)      args)   = "(= "      <> T.unwords (map cvtSV args) <> ")"
        sh (SBVApp (SetOp SetMember)     [e, s]) = "(select " <> cvtSV s <> " " <> cvtSV e <> ")"
        sh (SBVApp (SetOp SetInsert)     [e, s]) = "(store "  <> cvtSV s <> " " <> cvtSV e <> " true)"
        sh (SBVApp (SetOp SetDelete)     [e, s]) = "(store "  <> cvtSV s <> " " <> cvtSV e <> " false)"
        sh (SBVApp (SetOp SetIntersect)  args)   = "(intersection " <> T.unwords (map cvtSV args) <> ")"
        sh (SBVApp (SetOp SetUnion)      args)   = "(union "        <> T.unwords (map cvtSV args) <> ")"
        sh (SBVApp (SetOp SetSubset)     args)   = "(subset "       <> T.unwords (map cvtSV args) <> ")"
        sh (SBVApp (SetOp SetDifference) args)   = "(setminus "     <> T.unwords (map cvtSV args) <> ")"
        sh (SBVApp (SetOp SetComplement) args)   = "(complement "   <> T.unwords (map cvtSV args) <> ")"

        sh (SBVApp (TupleConstructor 0)   [])    = "mkSBVTuple0"
        sh (SBVApp (TupleConstructor n)   args)  = "((as mkSBVTuple" <> showText n <> " " <> smtType (KTuple (map kindOf args)) <> ") " <> T.unwords (map cvtSV args) <> ")"
        sh (SBVApp (TupleAccess      i n) [tup]) = "(proj_" <> showText i <> "_SBVTuple" <> showText n <> " " <> cvtSV tup <> ")"

        sh (SBVApp  RationalConstructor    [t, b]) = "(/ (to_real " <> cvtSV t <> ") (to_real " <> cvtSV b <> "))"

        sh (SBVApp Implies [a, b]) = "(=> " <> cvtSV a <> " " <> cvtSV b <> ")"

        sh inp@(SBVApp op args)
          | intOp, Just f <- lookup op smtOpIntTable
          = f True (map cvtSV args)
          | boolOp, Just f <- lookup op boolComps
          = f (map cvtSV args)
          | bvOp, Just f <- lookup op smtOpBVTable
          = f (any hasSign args) (map cvtSV args)
          | realOp, Just f <- lookup op smtOpRealTable
          = f (any hasSign args) (map cvtSV args)
          | fpOp, Just f <- lookup op smtOpFloatDoubleTable
          = f (any hasSign args) (map cvtSV args)
          | charOp || stringOp, Just f <- lookup op smtStringTable
          = f (map cvtSV args)
          | listOp, Just f <- lookup op smtListTable
          = f (map cvtSV args)
          | Just f <- lookup op uninterpretedTable
          = f (map cvtSV args)
          | True
          = error $ unlines [ ""
                            , "*** SBV.SMT.SMTLib2.cvtExp.sh: impossible happened; can't translate: " ++ show inp
                            , "***"
                            , "*** Applied to arguments of type: " ++ intercalate ", " (nub (map (show . kindOf) args))
                            , "***"
                            , "*** This can happen if the Num instance isn't properly defined for a lifted kind."
                            , "*** (See https://github.com/LeventErkok/sbv/issues/698 for a discussion.)"
                            , "***"
                            , "*** If you believe this is in error, please report!"
                            ]
          where smtOpBVTable  = [ (Plus,          lift2   "bvadd")
                                , (Minus,         lift2   "bvsub")
                                , (Times,         lift2   "bvmul")
                                , (UNeg,          lift1B  "not"    "bvneg")
                                , (Abs,           liftAbs)
                                , (Quot,          lift2S  "bvudiv" "bvsdiv")
                                , (Rem,           lift2S  "bvurem" "bvsrem")
                                , (Equal True,    eqBV)
                                , (Equal False,   eqBV)
                                , (NotEqual,      neqBV)
                                , (LessThan,      lift2S  "bvult" "bvslt")
                                , (GreaterThan,   lift2S  "bvugt" "bvsgt")
                                , (LessEq,        lift2S  "bvule" "bvsle")
                                , (GreaterEq,     lift2S  "bvuge" "bvsge")
                                ]

                -- Boolean comparisons.. SMTLib's bool type doesn't do comparisons, but Haskell does.. Sigh
                boolComps      = [ (LessThan,      blt)
                                 , (GreaterThan,   blt . swp)
                                 , (LessEq,        blq)
                                 , (GreaterEq,     blq . swp)
                                 ]
                               where blt [x, y] = "(and (not " <> x <> ") " <> y <> ")"
                                     blt xs     = error $ "SBV.SMT.SMTLib2.boolComps.blt: Impossible happened, incorrect arity (expected 2): " ++ show xs
                                     blq [x, y] = "(or (not " <> x <> ") " <> y <> ")"
                                     blq xs     = error $ "SBV.SMT.SMTLib2.boolComps.blq: Impossible happened, incorrect arity (expected 2): " ++ show xs
                                     swp [x, y] = [y, x]
                                     swp xs     = error $ "SBV.SMT.SMTLib2.boolComps.swp: Impossible happened, incorrect arity (expected 2): " ++ show xs

                smtOpRealTable =  smtIntRealShared
                               ++ [ (Quot,        lift2WM "/" "fp.div")
                                  ]

                smtOpIntTable  = smtIntRealShared
                               ++ [ (Quot,        lift2   "div")
                                  , (Rem,         lift2   "mod")
                                  ]

                smtOpFloatDoubleTable = smtIntRealShared
                                  ++ [(Quot, lift2WM "/" "fp.div")]

                smtIntRealShared  = [ (Plus,          lift2WM "+" "fp.add")
                                    , (Minus,         lift2WM "-" "fp.sub")
                                    , (Times,         lift2WM "*" "fp.mul")
                                    , (UNeg,          lift1FP "-" "fp.neg")
                                    , (Abs,           liftAbs)
                                    , (Equal True,    equal)
                                    , (Equal False,   equal)
                                    , (NotEqual,      notEqual)
                                    , (LessThan,      lift2Cmp  "<"  "fp.lt")
                                    , (GreaterThan,   lift2Cmp  ">"  "fp.gt")
                                    , (LessEq,        lift2Cmp  "<=" "fp.leq")
                                    , (GreaterEq,     lift2Cmp  ">=" "fp.geq")
                                    ]

                -- equality and comparisons are the only thing that works on uninterpreted sorts and pretty much everything else
                uninterpretedTable = [ (Equal True,  lift2S "="        "="        True)
                                     , (Equal False, lift2S "="        "="        True)
                                     , (NotEqual,    liftNS "distinct" "distinct" True)
                                     ]

                -- For strings, equality and comparisons are the only operators
                smtStringTable = [ (Equal True,  lift2S "="        "="        True)
                                 , (Equal False, lift2S "="        "="        True)
                                 , (NotEqual,    liftNS "distinct" "distinct" True)
                                 , (LessThan,    stringCmp False "str.<")
                                 , (GreaterThan, stringCmp True  "str.<")
                                 , (LessEq,      stringCmp False "str.<=")
                                 , (GreaterEq,   stringCmp True  "str.<=")
                                 ]

                -- For lists, equality is really the only operator. Also, not strong-equality due to lists of floats.
                -- Likewise here, things might change for comparisons
                smtListTable = [ (Equal False, lift2S "="        "="        True)
                               , (NotEqual,    liftNS "distinct" "distinct" True)
                               , (LessThan,    seqCmp False "seq.<")
                               , (GreaterThan, seqCmp True  "seq.<")
                               , (LessEq,      seqCmp False "seq.<=")
                               , (GreaterEq,   seqCmp True  "seq.<=")
                               ]

declareFun :: SV -> SBVType -> Maybe Text -> [Text]
declareFun sv = declareName (showText sv)

-- Restrict declared values to their SBV domains when necessary.
declareName :: Text -> SBVType -> Maybe Text -> [Text]
declareName s t mbCmnt = decl : nameRestrictions s t
  where decl = "(declare-fun " <> s <> " " <> cvtType t <> ")" <> trailingComment mbCmnt

-- | The assertions that restrict a declared name to the values of its type, see 'kindRestrictions'.
nameRestrictions :: Text -> SBVType -> [Text]
nameRestrictions s (SBVType inputKS) = restrict
  where (args, result) = case inputKS of
                          [] -> error $ "SBV.declareName: Unexpected empty type for: " ++ T.unpack s
                          _  -> (init inputKS, last inputKS)

        needsQuant    = not $ null args

        resultVar | needsQuant = binder "result"
                  | True       = s

        argList   = [binder ("a" <> showText i) | (i, _) <- zip [1::Int ..] args]
        argTList  = ["(" <> a <> " " <> smtType k <> ")" | (a, k) <- zip argList args]
        resultExp = "(" <> s <> " " <> T.unwords argList <> ")"

        restrict | null constraints = []   -- nothing to restrict in the result
                 | needsQuant  =    [               "(assert (forall (" <> T.unwords argTList <> ")"
                                    ,               "                (let ((" <> resultVar <> " " <> resultExp <> "))"
                                    ]
                                 <> (case constraints of
                                       []     ->  [ "                     true"]
                                       [x]    ->  [ "                     " <> x]
                                       (x:xs) ->  ( "                     (and " <> x)
                                               :  [ "                          " <> c | c <- xs]
                                               <> [ "                     )"])
                                 <> [        "                )))"]
                 | True        = case constraints of
                                  []     -> []
                                  [x]    -> ["(assert " <> x <> ")"]
                                  (x:xs) -> ( "(assert (and " <> x)
                                         :  [ "             " <> c | c <- xs]
                                         <> [ "        ))"]

        constraints = kindRestrictions resultVar result

-- | The solver leaves the value of some operations unspecified: Indexing a list out of its bounds, and getting a field of
-- an ADT value that was built with another constructor. Unspecified is fine, but it must still be a value of the right
-- type, and the solver does not know that if the type is one that we restrict: For it, the element of a list of rationals
-- is a real, and it can very well be an irrational one. So, given the kind of the result and the term that computes it,
-- we check the result against the restrictions of its kind, and use a value of that kind that satisfies them if it fails. The check never
-- fails when the operation is specified, since the list or the ADT value itself satisfies its restrictions. See
-- 'kindRestrictions' for what these are.
validResult :: Kind -> Text -> Text
validResult k term = case kindRestrictions v k of
                       [] -> term
                       rs -> case fallback v k of
                               Just d  -> "(let ((" <> v <> " " <> term <> ")) (ite " <> conjunction rs <> " " <> v <> " " <> d <> "))"
                               Nothing -> error $ unlines [ ""
                                                          , "*** Data.SBV: Unsupported: Extracting a value of type " ++ show k
                                                          , "***"
                                                          , "*** This type has restricted values in it, and SBV cannot construct"
                                                          , "*** a value of it to stand for the result when the extraction is not defined."
                                                          , "*** (i.e., indexing a list out of bounds, or the field of another constructor.)"
                                                          ]
  where v = binder "v"
        env = adtDefinitions k

        -- A value of the given kind that satisfies its restrictions, given the term for a value of that kind which
        -- might not. We keep the parts that have no restrictions as they are, and replace those that do.
        fallback :: Text -> Kind -> Maybe Text
        fallback nm kd
          | not (needsValidityIn env kd) = Just nm
          | True                         = case kd of
              -- Rebuilding a recursive value field by field may never end.
              KADT n _ _ | n `elem` recursiveADTs env -> do
                 (kd', c) <- closed kd
                 pure $ cvtCV $ CV kd' c
              KApp n args     -> fallback nm (resolveADT env n args)
              KChar           -> Just $ cvtCV $ CV kd $ CChar '\NUL'
              KRational       -> Just $ cvtCV $ CV kd $ CRational 0
              KList{}         -> Just $ cvtCV $ CV kd $ CList []
              KSet{}          -> Just $ cvtCV $ CV kd $ CSet (RegularSet Set.empty)
              KArray k1 k2    -> do (k2', d) <- closed k2
                                    pure $ cvtCV $ CV (KArray k1 k2') $ CArray $ ArrayModel [] d
              KTuple ks       -> do let tt = "SBVTuple" <> showText (length ks)
                                    fs <- sequence [fallback ("(proj_" <> showText i <> "_" <> tt <> " " <> nm <> ")") fk | (i, fk) <- zip [(1::Int)..] ks]
                                    pure $ "(mk" <> tt <> " " <> T.unwords fs <> ")"
              KADT ty dict cs -> listToMaybe [ if null fs then con else "(" <> con <> " " <> T.unwords fs <> ")"
                                             | (c, fks) <- cs
                                             , let con = "(as " <> T.pack c <> " " <> smtType kd <> ")"
                                             , Just fs <- [sequence [ fallback ("(get" <> T.pack c <> "_" <> showText i <> " " <> nm <> ")") (substituteADTVars ty dict fk)
                                                                    | (i, fk) <- zip [(1::Int)..] fks]]
                                             ]
              _               -> Nothing

        -- Build a closed value for an array element or a recursive result.
        -- A constructor can be used if we can build each of its fields. For
        -- a type parameter, all that matters is whether we have a value for
        -- it. Pass these values along with their kinds, computing them in
        -- the caller's scope, so Wrap (Wrap Char) is ordinary nesting.
        --
        -- This gives a finite cycle check even for an unrestricted growing
        -- type next to a restricted field, e.g. (Char, Loop Bool). Returning
        -- to the same declaration with the same available parameters cannot
        -- help us find a base constructor. No bound on nesting is needed.
        closed :: Kind -> Maybe (Kind, CVal)
        closed = build [] [] . byName

        build :: [(String, [Bool])] -> [(String, (Kind, Maybe (Kind, CVal)))] -> Kind -> Maybe (Kind, CVal)
        build busy bindings kd = case kd of
            KVar param      -> lookup param bindings >>= snd
            KApp n args     -> build busy bindings (resolveADT env n args)
            KBool           -> val $ CInteger 0
            KBounded{}      -> val $ CInteger 0
            KUnbounded      -> val $ CInteger 0
            KReal           -> val $ CAlgReal 0
            KFloat          -> val $ CFloat 0
            KDouble         -> val $ CDouble 0
            KRational       -> val $ CRational 0
            KFP eb sb       -> val $ CFP (fpZero False eb sb)
            KChar           -> val $ CChar '\NUL'
            KString         -> val $ CString ""
            KList{}         -> val $ CList []
            KSet{}          -> val $ CSet (RegularSet Set.empty)
            KTuple ks       -> do (ks', vs) <- mapAndUnzipM field ks
                                  pure (KTuple ks', CTuple vs)
            KArray k1 k2    -> do (k2', d) <- field k2
                                  pure (KArray (instantiate k1) k2', CArray (ArrayModel [] d))
            KADT ty dict cs
              | me `elem` busy -> Nothing
              | True -> listToMaybe [ (result, CADT (c, kvs))
                                    | (c, fs) <- cs
                                    , Just kvs <- [mapM (build (me : busy) params) fs]
                                    ]
              where params = [(param, (instantiate a, field a)) | (param, a) <- dict]
                    me     = (ty, [isJust value | (_, (_, value)) <- params])
                    result = KADT ty [(param, a) | (param, (a, _)) <- params] cs
          where field = build busy bindings
                instantiate = substituteADTVars "closed" [(param, a) | (param, (a, _)) <- bindings]
                val c = Just (instantiate kd, c)

-- | Rule out invalid values at declarations and quantifiers, for example
-- irrational reals in a Rational field.
kindRestrictions :: Text -> Kind -> [Text]
kindRestrictions nm k
  | needsValidity k = restrictionsIn (adtDefinitions k) Nothing nm k
  | True            = []

-- | Use the same declarations when checking a field of an accessor result as
-- when checking the whole value. A field may only name its type (KApp).
-- Only predicate definitions supply a rational check and unfold the root once.
restrictionsIn :: [Kind] -> Maybe RationalCheck -> Text -> Kind -> [Text]
restrictionsIn env definition = walk 0
  where mkAnd [] _context = []
        mkAnd [c] context = context c
        mkAnd cs  context = context $ "(and " <> T.unwords cs <> ")"

        defining  = isJust definition
        recursive = recursiveADTs env

        walk :: Int -> Text -> Kind -> [Text]
        -- An integer has denominator one. Giving Z3 this alternative inside
        -- initial recursive definitions helps it find models (combined queryE).
        -- Outside them the extra branch can make even simple intervals slow.
        walk _ nm KRational
          | Just TryIntegerFirst <- definition
          = ["(or (is_int " <> nm <> ") " <> rational <> ")"]
          | True = [rational]
          where rational = "(sbv.rat.isRational " <> nm <> ")"
        walk d nm (KApp n args) = walk d nm (resolveADT env n args)
        walk d nm k@(KADT n _ _)
          | n `elem` recursive, d > 0 || not defining
          = ["(" <> validityName k <> " " <> nm <> ")" | needsValidityIn env k]
        walk d nm (KList k)               = let fnm   = binder ("seq" <> showText d)
                                                cstrs = walk (d+1) ("(seq.nth " <> nm <> " " <> fnm <> ")") k
                                            in mkAnd cstrs $ \hole -> ["(forall ((" <> fnm <> " " <> smtType KUnbounded <> ")) (=> (and (>= " <> fnm <> " 0) (< " <> fnm <> " (seq.len " <> nm <> "))) " <> hole <> "))"]
        walk d nm (KSet k)
          -- A set of floats does not have the values that are never elements, see 'setNonElements'. There are
          -- only two of those, so we need no quantifier here.
          | isSomeKindOfFloat k           = ["(not (select " <> nm <> " " <> cvtCV (CV k e) <> "))" | e <- setNonElements k]
          | True                          = let fnm    = binder ("set" <> showText d)
                                                -- the restrictions are those of the element, and they apply to the members of the set
                                                cstrs  = ["(=> (select " <> nm <> " " <> fnm <> ") " <> c <> ")" | c <- walk (d+1) fnm k]
                                            in mkAnd cstrs $ \hole -> ["(forall ((" <> fnm <> " " <> smtType k <> ")) " <> hole <> ")"]
        walk d nm (KTuple ks)             = let tt        = "SBVTuple" <> showText (length ks)
                                                project i = "(proj_" <> showText i <> "_" <> tt <> " " <> nm <> ")"
                                                nmks      = [(project i, k) | (i, k) <- zip [1::Int ..] ks]
                                            in concatMap (uncurry (walk (d+1))) nmks
        walk d nm (KArray k1 k2)          = let fnm   = binder ("array" <> showText d)
                                                cstrs = walk (d+1) ("(select " <> nm <> " " <> fnm <> ")") k2
                                            in mkAnd cstrs $ \hole -> ["(forall ((" <> fnm <> " " <> smtType k1 <> ")) " <> hole <> ")"]
        walk d nm k@(KADT ty dict pureFS) = concatMap constructor pureFS
          where -- The fields of a constructor are restricted only if the value is built with that constructor. Otherwise
                -- the accessor is unspecified, and it need not produce a value of the right kind. See 'validResult' for
                -- how we deal with those when we see an accessor.
                constructor (c, ks) = let accs  = ["(get" <> T.pack c <> "_" <> showText i <> " " <> nm <> ")" | (i, _) <- zip [(1::Int)..] ks]
                                          cstrs = concat [walk (d+1) a (substituteADTVars ty dict fk) | (a, fk) <- zip accs ks]
                                          -- we avoid testers here, solvers differ on how they want them written for parameterized types
                                          isC   = "(= " <> nm <> " ((as " <> T.pack c <> " " <> smtType k <> ") " <> T.unwords accs <> "))"
                                          -- For a nested parametric type, the ascription also introduces the
                                          -- concrete sort before its selectors. Otherwise Z3 can find getWrap_1
                                          -- ambiguous for a field of type Wrap (Wrap a), even with one constructor.
                                      in if defining && length pureFS > 1
                                         then mkAnd cstrs $ \hole -> ["(ite " <> isC <> " " <> hole <> " true)"]
                                         else if length pureFS > 1 || (d > 0 && not (null dict))
                                              then mkAnd cstrs $ \hole -> ["(=> " <> isC <> " " <> hole <> ")"]
                                              else cstrs

        walk _ _ _ = []

-----------------------------------------------------------------------------------------------
-- Casts supported by SMTLib. (From: <https://smt-lib.org/theories-FloatingPoint.shtml>)
--   ; from another floating point sort
--   ((_ to_fp eb sb) RoundingMode (_ FloatingPoint mb nb) (_ FloatingPoint eb sb))
--
--   ; from real
--   ((_ to_fp eb sb) RoundingMode Real (_ FloatingPoint eb sb))
--
--   ; from signed machine integer, represented as a 2's complement bit vector
--   ((_ to_fp eb sb) RoundingMode (_ BitVec m) (_ FloatingPoint eb sb))
--
--   ; from unsigned machine integer, represented as bit vector
--   ((_ to_fp_unsigned eb sb) RoundingMode (_ BitVec m) (_ FloatingPoint eb sb))
--
--   ; to unsigned machine integer, represented as a bit vector
--   ((_ fp.to_ubv m) RoundingMode (_ FloatingPoint eb sb) (_ BitVec m))
--
--   ; to signed machine integer, represented as a 2's complement bit vector
--   ((_ fp.to_sbv m) RoundingMode (_ FloatingPoint eb sb) (_ BitVec m))
--
--   ; to real
--   (fp.to_real (_ FloatingPoint eb sb) Real)
-----------------------------------------------------------------------------------------------

handleFPCast :: Kind -> Kind -> Text -> Text -> Text
handleFPCast kFromIn kToIn rm input
  | kFrom == kTo
  = input
  | True
  = "(" <> cast kFrom kTo input <> ")"
  where addRM a s = s <> " " <> rm <> " " <> a

        kFrom = simplify kFromIn
        kTo   = simplify kToIn

        simplify KFloat  = KFP   8 24
        simplify KDouble = KFP  11 53
        simplify k       = k

        size (eb, sb) = showText eb <> " " <> showText sb

        -- To go and back from Ints, we detour through reals
        cast KUnbounded (KFP eb sb) a = "(_ to_fp " <> size (eb, sb) <> ") "  <> rm <> " (to_real " <> a <> ")"
        cast KFP{}      KUnbounded  a = "to_int (fp.to_real (fp.roundToIntegral " <> rm <> " " <> a <> "))"

        -- To floats
        cast (KBounded False _) (KFP eb sb) a = addRM a $ "(_ to_fp_unsigned " <> size (eb, sb) <> ")"
        cast (KBounded True  _) (KFP eb sb) a = addRM a $ "(_ to_fp "          <> size (eb, sb) <> ")"
        cast KReal              (KFP eb sb) a = addRM a $ "(_ to_fp "          <> size (eb, sb) <> ")"
        cast KFP{}              (KFP eb sb) a = addRM a $ "(_ to_fp "          <> size (eb, sb) <> ")"

        -- From float/double
        cast KFP{} (KBounded False m) a = addRM a $ "(_ fp.to_ubv " <> showText m <> ")"
        cast KFP{} (KBounded True  m) a = addRM a $ "(_ fp.to_sbv " <> showText m <> ")"

        -- To real
        cast KFP{} KReal a = "fp.to_real" <> " " <> a

        -- Nothing else should come up:
        cast f  d  _ = error $ "SBV.SMTLib2: Unexpected FPCast from: " ++ show f ++ " to " ++ show d

rot :: Text -> Int -> SV -> Text
rot o c x = "((_ " <> o <> " " <> showText c <> ") " <> cvtSV x <> ")"

shft :: Text -> Text -> SV -> SV -> Text
shft oW oS x c = "(" <> o <> " " <> cvtSV x <> " " <> cvtSV c <> ")"
   where o = if hasSign x then oS else oW

-- ADT operations
handleADT :: SolverCapabilities -> ADTOp -> [SV] -> Text
handleADT caps op args = case args of
                          [] -> f
                          _  -> "(" <> f <> " " <> T.unwords (map cvtSV args) <> ")"
  where f = case op of
              ADTConstructor nm k -> ascribe nm k
              ADTTester      nm k -> if supportsDirectTesters caps
                                     then nm
                                     else ascribe nm k
              ADTAccessor    nm _ _ -> nm

        ascribe nm k = "(as " <> nm <> " " <> smtType k <> ")"

-- | Handle an ADT operation that is applied to arguments. See 'validResult' for accessors.
applyADT :: SolverCapabilities -> ADTOp -> [SV] -> Text
applyADT caps op args = case (op, args) of
                          (ADTAccessor _ k _, _:_) -> validResult k res
                          _                      -> res
  where res = handleADT caps op args

-- | Handle a kind-cast. This function only needs to cover the conversions that the type-safe API can actually
-- produce; the dynamic 'Data.SBV.Dynamic.svFromIntegral' can request other combinations, which we reject with an error.
--
-- The type-safe generators of a 'KindCast' are:
--
--     * 'Data.SBV.sFromIntegral' : @Integral a => SBV a -> SBV b@. The source is 'Integral', so it is always 'KBounded'
--       or 'KUnbounded'; the target is any @Num@/@SymVal@ kind (bounded, unbounded, real, rational, or float/double/FP).
--     * 'Data.SBV.sRealToSIntegerFloor': only ever emits @KReal -> KUnbounded@.
--     * shift-amount adjustment: only ever emits @KBounded -> KBounded@.
--
-- So the reachable (from, to) pairs are exactly:
--
--     * @KBounded   -> {KBounded, KUnbounded, KReal, KRational, KFloat/KDouble/KFP}@
--     * @KUnbounded -> {KBounded, KUnbounded, KReal, KRational, KFloat/KDouble/KFP}@
--     * @KReal      -> KUnbounded@
--
--     * @KRational  -> {KUnbounded, KReal}@
--
-- All of these are handled below (float/double/FP targets are routed through 'handleFPCast' via @tryFPCast@). Note
-- that a real can only be a source via 'Data.SBV.sRealToSIntegerFloor', which targets 'KUnbounded'. Likewise, a rational
-- can only be a source via 'Data.SBV.sRationalToSIntegerFloor' and 'Data.SBV.sRationalToSReal'. The remaining directions
-- are unreachable and left to 'error'.
handleKindCast :: SMTConfig -> Kind -> Kind -> Text -> Text
handleKindCast cfg kFrom kTo a
  | kFrom == kTo
  = a
  | True
  = case kFrom of
      KBounded s m -> case kTo of
                        KReal        -> handleKindCast cfg KUnbounded KReal     (handleKindCast cfg kFrom KUnbounded a)
                        KRational    -> handleKindCast cfg KUnbounded KRational (handleKindCast cfg kFrom KUnbounded a)
                        KBounded _ n -> fromBV (if s then signExtend else zeroExtend) m n
                        KUnbounded   -> if s then "(sbv_to_int " <> a <> ")"
                                             else "(ubv_to_int " <> a <> ")"
                        _            -> tryFPCast

      KUnbounded   -> case kTo of
                        KReal        -> "(to_real " <> a <> ")"
                        KBounded _ n -> "((_ int_to_bv " <> showText n <> ") " <> a <> ")"
                        KRational    -> "(to_real " <> a <> ")"
                        _            -> tryFPCast

      KReal        -> case kTo of
                        KUnbounded   -> "(to_int " <> a <> ")"
                        _            -> tryFPCast

      -- Rationals are reals for the solver: Going to a real is the identity, going to an integer is the floor.
      KRational    -> case kTo of
                        KReal        -> a
                        KUnbounded   -> "(to_int " <> a <> ")"
                        _            -> tryFPCast

      _            -> tryFPCast

  where -- Use round-to-nearest, ties-to-even for all floating-point formats.
        tryFPCast
          | any isSomeKindOfFloat [kFrom, kTo]
          = handleFPCast kFrom kTo (solverRoundingMode cfg RoundNearestTiesToEven) a
          | True
          = error $ "SBV.SMTLib2: Unexpected cast from: " ++ show kFrom ++ " to " ++ show kTo

        fromBV upConv m n
         | n > m  = upConv  (n - m)
         | m == n = a
         | True   = extract (n - 1)

        signExtend i = "((_ sign_extend " <> showText i <> ") "   <> a <> ")"
        zeroExtend i = "((_ zero_extend " <> showText i <> ") "   <> a <> ")"
        extract    i = "((_ extract "     <> showText i <> " 0) " <> a <> ")"

-- Translation of pseudo-booleans, in case the solver supports them
handlePB :: PBOp -> [Text] -> Text
handlePB (PB_AtMost  k) args = "((_ at-most "  <> showText k                                               <> ") " <> T.unwords args <> ")"
handlePB (PB_AtLeast k) args = "((_ at-least " <> showText k                                               <> ") " <> T.unwords args <> ")"
handlePB (PB_Exactly k) args = "((_ pbeq "     <> T.unwords (map showText (k : replicate (length args) 1)) <> ") " <> T.unwords args <> ")"
handlePB (PB_Eq cs   k) args = "((_ pbeq "     <> T.unwords (map showText (k : cs))                        <> ") " <> T.unwords args <> ")"
handlePB (PB_Le cs   k) args = "((_ pble "     <> T.unwords (map showText (k : cs))                        <> ") " <> T.unwords args <> ")"
handlePB (PB_Ge cs   k) args = "((_ pbge "     <> T.unwords (map showText (k : cs))                        <> ") " <> T.unwords args <> ")"

-- Translation of pseudo-booleans, in case the solver does *not* support them
reducePB :: PBOp -> [Text] -> Text
reducePB op args = case op of
                     PB_AtMost  k -> "(<= " <> addIf (repeat 1) <> " " <> showText k <> ")"
                     PB_AtLeast k -> "(>= " <> addIf (repeat 1) <> " " <> showText k <> ")"
                     PB_Exactly k -> "(=  " <> addIf (repeat 1) <> " " <> showText k <> ")"
                     PB_Le cs   k -> "(<= " <> addIf cs         <> " " <> showText k <> ")"
                     PB_Ge cs   k -> "(>= " <> addIf cs         <> " " <> showText k <> ")"
                     PB_Eq cs   k -> "(=  " <> addIf cs         <> " " <> showText k <> ")"

  where addIf :: [Int] -> Text
        addIf cs = "(+ " <> T.unwords ["(ite " <> a <> " " <> showText c <> " 0)" | (a, c) <- zip args cs] <> ")"

-- | Translate an option setting to SMTLib. Note the SetLogic/SetInfo discrepancy.
setSMTOption :: SMTConfig -> SMTOption -> Text
setSMTOption cfg = set
  where set (DiagnosticOutputChannel   f)           = opt [":diagnostic-output-channel",   showText f]
        set (ProduceAssertions         b)           = opt [":produce-assertions",          smtBool b]
        set (ProduceAssignments        b)           = opt [":produce-assignments",         smtBool b]
        set (ProduceProofs             b)           = opt [":produce-proofs",              smtBool b]
        set (ProduceInterpolants       b)           = opt [":produce-interpolants",        smtBool b]
        set (ProduceUnsatAssumptions   b)           = opt [":produce-unsat-assumptions",   smtBool b]
        set (ProduceUnsatCores         b)           = opt [":produce-unsat-cores",         smtBool b]
        set (ProduceAbducts            b)           = opt [":produce-abducts",             smtBool b]
        set (RandomSeed                i)           = opt [":random-seed",                 showText i]
        set (ReproducibleResourceLimit i)           = opt [":reproducible-resource-limit", showText i]
        set (SMTVerbosity              i)           = opt [":verbosity",                   showText i]
        set (OptionKeyword ":smtlib2_compliant" _)
          | not (smtLib2Compliant cfg)              = ""
        set (OptionKeyword          k as)           = opt (T.pack k : map T.pack as)
        set (SetLogic                  l)           = logicString cfg l
        set (SetInfo                k as)           = info (T.pack k : map T.pack as)
        set (SetTimeOut                i)           = opt $ timeOut i

        opt   xs = "(set-option " <> T.unwords xs <> ")"
        info  xs = "(set-info "   <> T.unwords xs <> ")"

        -- timeout is not standard. We distinguish between CVC/Z3. All else follows z3
        -- The value is in milliseconds, which is how z3/CVC interpret it
        timeOut i = case name (solver cfg) of
                     CVC5 -> [":tlimit-per", showText i]
                     _    -> [":timeout",    showText i]

        -- SMTLib's True/False is spelled differently than Haskell's.
        smtBool :: Bool -> Text
        smtBool True  = "true"
        smtBool False = "false"

-- | Set the logic, accounting for solver inconsistencies.
logicString :: SMTConfig -> Logic -> Text
logicString cfg = pick
  where
    slvr = name (solver cfg)

    -- This is more or less showText, but with exceptions:
    --
    --    Logic_ALL : HO_ALL for CVC5 to get support for higher-order features.
    --    QF_FPBV   : Bitwuzla calls it QF_BVFP. See: https://github.com/LeventErkok/sbv/issues/774
    --    Logic_NONE: Sets nothing, just sets a comment
    pick Logic_ALL | CVC5     <- slvr = wrap "HO_ALL"
    pick QF_FPBV   | Bitwuzla <- slvr = wrap "QF_BVFP"
    pick Logic_NONE                   = "; NB. not setting the logic per user request of Logic_NONE"

    -- Fall thru
    pick l = wrap (showText l)

    wrap l = "(set-logic " <> l <> ")"

{- HLint ignore module "Use record patterns" -}
