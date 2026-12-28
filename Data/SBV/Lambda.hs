-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Lambda
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Generating lambda-expressions, constraints, and named functions, for (limited)
-- higher-order function support in SBV.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleContexts     #-}
{-# LANGUAGE FlexibleInstances    #-}
{-# LANGUAGE NamedFieldPuns       #-}
{-# LANGUAGE OverloadedStrings    #-}
{-# LANGUAGE TupleSections        #-}
{-# LANGUAGE UndecidableInstances #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-orphans #-}

module Data.SBV.Lambda (
            lambda,      lambdaStr
          , lambdaWithInfo, LambdaInfo(..)
          , constraint,  constraintStr
          , LambdaScope(..)
        ) where

import Control.Monad       (join)
import Control.Monad.Trans (liftIO, MonadIO)

import qualified Data.Text as T

import Data.SBV.Core.Data
import Data.SBV.Core.Kind
import Data.SBV.SMT.SMTLib2
import Data.SBV.Utils.Lib       (barify, mapToSortedList, showText)
import Data.SBV.Utils.PrettyNum

import           Data.SBV.Core.Symbolic hiding   (mkNewState)
import qualified Data.SBV.Core.Symbolic as     S (mkNewState)

import Data.IORef (readIORef, modifyIORef')
import Data.List
import Data.Maybe (fromMaybe)
import qualified Data.Map.Strict as Map

import qualified Data.Foldable as F
import qualified Data.Set      as Set

import qualified Data.Generics.Uniplate.Data as G

-- | What's the scope of the generated lambda?
data LambdaScope = HigherOrderArg   -- This lambda will be firstified, hence can't have any free variables
                 | TopLevel         -- This lambda is used to represent a quantified axiom, can have free vars

-- LambdaInfo is defined in Data.SBV.Core.Symbolic and re-exported from here for backwards compatibility.

data Defn = Defn [String]                        -- The uninterpreted names referred to in the body
                 [String]                        -- Free variables (i.e., not uninterpreted nor bound in the definition itself)
                 (Maybe [(Quantifier, T.Text)])  -- Param declaration groups, if any
                 [[T.Text]]                      -- For each param group, the restrictions on the values of the params
                 (Int -> T.Text)                 -- Body, given the tab amount.

-- | Make a new substate from the incoming state, sharing parts as necessary
inSubState :: MonadIO m => LambdaScope -> State -> (State -> m b) -> m b
inSubState scope inState comp = do

        newLevel <- do ll <- liftIO $ readIORef (rLambdaLevel inState)
                       pure $ case ll of
                                Nothing -> -- We used to error out here, as this is nested-lambda
                                           -- But the recent fixes to support for higher-order functions made this
                                           -- unnecessary. (I hope!)
                                           Just 0
                                Just i  -> case scope of
                                             HigherOrderArg -> Nothing
                                             TopLevel       -> Just $ i + 1

        stEmpty <- S.mkNewState (stCfg inState) (LambdaGen newLevel)

        let share fld = fld inState   -- reuse the field from the parent-context
            fresh fld = fld stEmpty   -- create a new field here

        -- freshen certain fields, sharing some from the parent, and run the comp
        -- Here's the guidance:
        --
        --    * Anything that's "shared" updates the calling context. It better be the case
        --      that the caller can handle that info.
        --    * Anything that's "fresh" will be used in this substate, and will be forgotten.
        --      It better be the case that in "toLambda" below, you do something with it.
        --
        -- Note the above applies to all the IORefs, which is most of the state, though
        -- not all. In particular, a lambda must inherit the caller's short-circuit
        -- semantics even though it has its own run mode.
        comp State {
                   -- These are not IORefs; so we share by copying  the value; changes won't be copied back
                     sbvContext     = share sbvContext
                   , pathCond       = share pathCond
                   , startTime      = share startTime
                   , stForCodeGen   = share stForCodeGen

                   -- These are shared IORef's; and is shared, so they will be copied back to the parent state
                   , rProgInfo             = share rProgInfo
                   , rIncState             = share rIncState
                   , rCInfo                = share rCInfo
                   , rUsedKinds            = share rUsedKinds
                   , rUsedLbls             = share rUsedLbls
                   , rUIMap                = share rUIMap
                   , rUserFuncs            = share rUserFuncs
                   , rNameRoles            = share rNameRoles
                   , rRelations            = share rRelations
                   , rInfiniteCases        = share rInfiniteCases
                   , rCompilingFuncs       = share rCompilingFuncs
                   , rCgMap                = share rCgMap
                   , rDefns                = share rDefns
                   , rMeasureChecks        = share rMeasureChecks
                   , rFuncLambdaInfos      = share rFuncLambdaInfos
                   , rSkipMeasureChecks    = share rSkipMeasureChecks
                   , rNoTermCheckFunctions = share rNoTermCheckFunctions
                   , rSMTOptions           = share rSMTOptions
                   , rOptGoals             = share rOptGoals
                   , rAsserts              = share rAsserts
                   , rAssertCtr            = share rAssertCtr
                   , rModelState           = share rModelState
                   , rPartitionVars        = share rPartitionVars

                   -- Everything else is fresh in the substate; i.e., will not copy back
                   , stCfg        = fresh stCfg
                   , runMode      = fresh runMode
                   , rctr         = fresh rctr
                   , freshNameCtr = fresh freshNameCtr
                   , rLambdaLevel = fresh rLambdaLevel
                   , rtblMap      = fresh rtblMap
                   , rinps        = fresh rinps
                   , rlambdaInps  = fresh rlambdaInps
                   , rConstraints = fresh rConstraints
                   , rObservables = fresh rObservables
                   , routs        = fresh routs
                   , spgm         = fresh spgm
                   , rconstMap    = fresh rconstMap
                   , rexprMap     = fresh rexprMap
                   , rSVCache     = fresh rSVCache
                   , rCheckedCache = fresh rCheckedCache
                   , rQueryState  = fresh rQueryState

                   -- keep track of our parent
                   , parentState = Just inState
                   }

-- In this case, we expect just one group of parameters, with universal quantification
extractAllUniversals :: [(Quantifier, T.Text)] -> T.Text
extractAllUniversals [(ALL, s)] = s
extractAllUniversals other      = error $ unlines [ ""
                                                  , "*** Data.SBV.Lambda: Impossible happened. Got existential quantifiers."
                                                  , "***"
                                                  , "***  Params: " ++ show (map (\(q, t) -> (q, T.unpack t)) other)
                                                  , "***"
                                                  , "*** Please report this as a bug!"
                                                  ]


-- | Generic creator for anonymous lambdas.
lambdaGen :: (MonadIO m, Lambda (SymbolicT m) a) => LambdaScope -> (Defn -> b) -> State -> Kind -> a -> m b
lambdaGen scope trans inState fk f = inSubState scope inState $ \st -> handleLambdaDefn trans <$> convert st fk (mkLambda st f)

-- | Apply a lambda translation after enforcing SBV's no-captured-variables
-- rule and preserving its established diagnostic.
handleLambdaDefn :: (Defn -> b) -> Defn -> b
handleLambdaDefn trans d@(Defn _ frees _ _ _)
  | null frees
  = trans d
  | True
  = error $ unlines [ ""
                    , "*** Data.SBV.Lambda: Detected free variables passed to a lambda."
                    , "***"
                    , "***  Free vars : " ++ unwords frees
                    , "***  Definition: " ++ shift (lines (sh d))
                    , "***"
                    , "*** SBV currently does not support lambda-functions that capture variables. For"
                    , "*** instance, consider:"
                    , "***"
                    , "***     map (\\x -> map (\\y -> x + y))"
                    , "***"
                    , "*** where the inner 'map' uses 'x', bound by the outer 'map'. Instead, create"
                    , "*** a closure instead:"
                    , "***"
                    , "***     map (\\x -> map (Closure { closureEnv = x"
                    , "***                             , closureFun = \\env y -> env + y"
                    , "***                             }))"
                    , "***"
                    , "*** which will explicitly create the closure before calling 'map'. The environment can"
                    , "*** be any symbolic value: You can use a tuple to support multiple free variables."
                    , "***"
                    , "*** (SBV firstifies higher-order functions via a simple translation to make it fit with"
                    , "*** SMTLib's first-order logic. This translation does not currently support free"
                    , "*** variables. In technical terms, we would need to do closure conversion and lambda-lifting."
                    , "*** SBV isn't capable of doing the closure-conversion part, relying on the user to do so.)"
                    , "***"
                    , "*** Please rewrite your program to create a closure and use that as an argument."
                    , "*** If this solution isn't applicable, or if you'd like help doing so, please get in"
                    , "*** touch for further possible enhancements."
                    ]
 where sh (Defn _unints _frees Nothing       _ body) = T.unpack (body 0)
       sh (Defn _unints _frees (Just params) _ body) = "(lambda " ++ T.unpack (extractAllUniversals params) ++ "\n" ++ T.unpack (body 2) ++ ")"

       shift []     = []
       shift (x:xs) = intercalate "\n" (x : map tab xs)
         where tab s = "***              " ++ s

-- | Create an SMTLib lambda, in the given state.
lambda :: (MonadIO m, Lambda (SymbolicT m) a) => State -> LambdaScope -> Kind -> a -> m SMTDef
lambda inState scope fk = lambdaGen scope mkLam inState fk
   where mkLam (Defn unints _frees params _ body) = SMTDef fk unints (extractAllUniversals <$> params) body

-- | Like 'lambda', but also returns the sub-state's DAG info for measure verification.
lambdaWithInfo :: (MonadIO m, Lambda (SymbolicT m) a) => State -> LambdaScope -> Kind -> a -> m (SMTDef, LambdaInfo)
lambdaWithInfo inState scope fk f = inSubState scope inState $ \st -> do
   defn <- handleDefn <$> convert st fk (mkLambda st f)
   info <- liftIO $ extractLambdaInfo st
   pure (smtDefWithInfo defn info, info)
   where handleDefn d@(Defn _ frees _ _ _)
            | null frees = mkLam d
            | True       = error $ unlines [ ""
                                           , "*** Data.SBV.Lambda: Detected free variables in a function with a measure."
                                           , "***  Free vars: " ++ unwords frees
                                           ]
         mkLam (Defn unints _frees params _ body) = SMTDef fk unints (extractAllUniversals <$> params) body

-- | Extract DAG information from a lambda sub-state.
extractLambdaInfo :: State -> IO LambdaInfo
extractLambdaInfo st = do
   SBVPgm asgns <- readIORef (spgm st)
   linps        <- readIORef (rlambdaInps st)
   outs         <- readIORef (routs st)
   cmap         <- readIORef (rconstMap st)
   tables       <- map arrange . mapToSortedList <$> readIORef (rtblMap st)
   let params = [(q, getSV nsv) | (q, nsv) <- F.toList linps]
       outSV  = case F.toList outs of
                  [o] -> o
                  os  -> error $ "Data.SBV.Lambda.extractLambdaInfo: expected exactly one output, got " ++ show (length os)
   pure LambdaInfo { liAssignments = asgns
                   , liParams      = params
                   , liOutput      = outSV
                   , liConsts      = map swap $ Map.toList cmap
                   , liTables      = tables
                   }
   where arrange (i, (indexKind, resultKind, elements)) = ((i, indexKind, resultKind), elements)
         swap (a, b) = (b, a)

-- | Run a computation that compiles an anonymous piece: An array defined by a lambda, or a quantified formula. These are
-- rendered separately from the body of the function they appear in, so the termination checker does not see the calls
-- they make. We note that we are inside one, so that a recursive call from there can be rejected. See 'CompileFrame'.
-- (A lambda passed to a higher-order function does not need this: The function it is passed to is specialized
-- to it, and the body of the specialized function makes the calls in plain sight.)
nestedPiece :: MonadIO m => State -> String -> m a -> m a
nestedPiece st what act = do
   liftIO $ modifyIORef' (rCompilingFuncs st) (CompilingNested what :)
   r <- act
   liftIO $ modifyIORef' (rCompilingFuncs st) (drop 1)
   pure r

-- | Create an anonymous lambda, rendered as n SMTLib string. The kind passed is the kind of the final result.
lambdaStr :: (MonadIO m, Lambda (SymbolicT m) a) => State -> LambdaScope -> Kind -> a -> m SMTLambda
lambdaStr inState HigherOrderArg fk f = SMTLambda <$> lambdaGen HigherOrderArg renderLambdaDefn inState fk f
lambdaStr inState TopLevel       fk f = nestedPiece inState "an array defined by a lambda" $ inSubState TopLevel inState $ \st -> do
  defn <- convert st fk (mkLambda st f)
  let rendered = handleLambdaDefn renderLambdaDefn defn
  rendered `seq` do lambdaInfo <- liftIO $ extractLambdaInfo st
                    pure (smtLambdaWithInfo rendered lambdaInfo)

-- | Render a validated anonymous lambda in its canonical SMT-Lib form.
renderLambdaDefn :: Defn -> T.Text
renderLambdaDefn (Defn _unints _frees Nothing       _ body) = body 0
renderLambdaDefn (Defn _unints _frees (Just params) _ body) = "(lambda " <> extractAllUniversals params <> "\n" <> body 2 <> ")"

-- | Generic constraint generator.
constraintGen :: (MonadIO m, Constraint (SymbolicT m) a) => LambdaScope -> ([String] -> (Int -> T.Text) -> b) -> State -> a -> m b
constraintGen scope trans inState@State{rProgInfo} f = do
   -- indicate we have quantifiers
   liftIO $ modifyIORef' rProgInfo (\u -> u{hasQuants = True})

   let mkDef (Defn deps _frees Nothing       _      body) = trans deps body
       mkDef (Defn deps _frees (Just params) restrs body) = trans deps $ \i -> T.unwords (zipWith mkGroup params restrs) <> "\n"
                                                                            <> body (i + 2)
                                                                            <> T.replicate (length params + length (filter (not . null) restrs)) ")"

       -- The quantified variables must range over valid values only: For a universal, the restrictions are assumed;
       -- for an existential, they are required. See 'kindRestrictions'.
       mkGroup (ALL, s) rs = "(forall " <> s <> restrict "=>"  rs
       mkGroup (EX,  s) rs = "(exists " <> s <> restrict "and" rs

       restrict _  []  = ""
       restrict op [r] = " (" <> op <> " " <> r
       restrict op rs  = " (" <> op <> " (and " <> T.unwords rs <> ")"

   nestedPiece inState "a quantified formula" $ inSubState scope inState $ \st -> mkDef <$> convert st KBool (mkConstraint st f >>= output >> pure ())

-- | A constraint can be turned into a boolean
instance Constraint Symbolic a => QuantifiedBool a where
  quantifiedBool qb = SBV $ SVal KBool $ Right $ cache f
    where f st = liftIO $ constraint st qb

-- | Generate a constraint.
-- We allow free variables here (first arg of constraintGen). This might prove to be not kosher!
constraint :: (MonadIO m, Constraint (SymbolicT m) a) => State -> a -> m SV
constraint st = join . constraintGen TopLevel mkSV st
   where mkSV _deps d = liftIO $ newExpr st KBool (SBVApp (QuantifiedBool (d 0)) [])

-- | Generate a constraint, string version
-- We allow free variables here (first arg of constraintGen). This might prove to be not kosher!
constraintStr :: (MonadIO m, Constraint (SymbolicT m) a) => State -> a -> m String
constraintStr = constraintGen TopLevel toStr
   where toStr deps body = T.unpack $ T.intercalate "\n" [ "; user defined axiom: " <> T.pack (depInfo deps)
                                                          , "(assert " <> body 2 <> ")"
                                                          ]

         depInfo [] = ""
         depInfo ds = "[Refers to: " ++ intercalate ", " ds ++ "]"

-- | Convert to an appropriate SMTLib representation.
convert :: MonadIO m => State -> Kind -> SymbolicT m () -> m Defn
convert st expectedKind comp = do
   ((), res)   <- runSymbolicInState st comp
   curProgInfo <- liftIO $ readIORef (rProgInfo st)
   level       <- liftIO $ readIORef (rLambdaLevel st)
   frames      <- liftIO $ readIORef (rCompilingFuncs st)
   let self = case frames of
                CompilingFunction nm : _ -> Just (Uninterpreted (T.pack (barify nm)))
                CompilingNested{}    : _ -> Nothing
                []                       -> Nothing
   pure $ toLambda level curProgInfo (stCfg st) expectedKind self res

-- | Convert the result of a symbolic run to a more abstract representation
toLambda :: Maybe Int -> ProgInfo -> SMTConfig -> Kind -> Maybe Op -> Result -> Defn
toLambda level curProgInfo cfg expectedKind self result@Result{resAsgns = SBVPgm asgnsSeq} = sh result
 where tbd xs = error $ unlines $ "*** Data.SBV.lambda: Unsupported construct." : map ("*** " ++) ("" : xs ++ ["", report])
       bad xs = error $ unlines $ "*** Data.SBV.lambda: Impossible happened."   : map ("*** " ++) ("" : xs ++ ["", bugReport])
       report    = "Please request this as a feature at https://github.com/LeventErkok/sbv/issues"
       bugReport = "Please report this at https://github.com/LeventErkok/sbv/issues"

       sh (Result _hasQuants    -- Has quantified booleans? Does not apply

                  _ki           -- Kind info, we're assuming that all the kinds used are already available in the surrounding context.
                                -- There's no way to create a new kind in a lambda. If a new kind is used, it should be registered.

                  _qcInfo       -- Quickcheck info, does not apply, ignored

                  _observables  -- Observables: There's no way to display these, so ignore

                  _codeSegs     -- UI code segments: Again, shouldn't happen; if present, error out

                  is            -- Inputs

                  ( _allConsts  -- Not needed, consts are sufficient for this translation
                  , consts      -- constants used
                  )

                  tbls          -- Tables

                  _uis          -- Uninterpreted constants: nothing to do with them
                  _axs          -- Axioms definitions    : nothing to do with them

                  pgm           -- Assignments

                  cstrs         -- Additional constraints: Not currently supported inside lambda's
                  assertions    -- Assertions: Not currently supported inside lambda's

                  outputs       -- Outputs of the lambda (should be singular)
         )
         | not (null cstrs)
         = tbd [ "Constraints."
               , "  Saw: " ++ show (length cstrs) ++ " additional constraint(s)."
               ]
         | not (null assertions)
         = tbd [ "Assertions."
               , "  Saw: " ++ intercalate ", " [n | (n, _, _) <- assertions]
               ]

         {- Simply ignore the observables, instead of choking on them,
          - This allows for more robust coding, though it might be confusing.
         | not (null observables)
         = tbd [ "Observables."
               , "  Saw: " ++ intercalate ", " [n | (n, _, _) <- observables]
               ]
         -}

         | kindOf out /= expectedKind
         = bad [ "Expected kind and final kind do not match"
               , "   Saw     : " ++ show (kindOf out)
               , "   Expected: " ++ show expectedKind
               ]
         | True
         = res
         where res = Defn (nub [T.unpack nm | Uninterpreted nm <- G.universeBi allOps])
                          frees
                          mbParam
                          restrictions
                          body

               -- Below can simply be defined as: nub (sort (G.universeBi asgnsSeq))
               -- Alas, it turns out this is really expensive when we have nested lambdas, so we do an explicit walk
               allOps = Set.toList $ foldl' (\sofar (_, SBVApp o _) -> Set.insert o sofar) Set.empty asgnsSeq

               params = case is of
                          ResultTopInps as -> bad [ "Top inputs"
                                                  , "   Saw: " ++ show as
                                                  ]
                          ResultLamInps xs -> map (\(q, v) -> (q, getSV v)) xs

               frees = map show badFrees
                 where (defs, uses) = unzip [(d, u) | (d, SBVApp _ u) <- F.toList asgnsSeq]
                       defSet       = Set.fromList (defs ++ map snd params ++ map fst constants)
                       useSet       = Set.fromList (concat uses)
                       allFrees     = Set.toList (useSet `Set.difference` defSet)
                       badFrees     = filter (not . global . getId . swNodeId) allFrees

                       -- is this a global?
                       global (_, Just 0, _) = True
                       global (_, _     , n) = n < 0  -- -1/-2 for false true

               mbParam
                 | null params = Nothing
                 | True        = Just [(q, paramList (map snd l)) | l@((q, _) : _)  <- pGroups]
                 where pGroups = groupBy (\(q1, _) (q2, _) -> q1 == q2) params
                       paramList ps = "(" <> T.unwords (map (\p -> "(" <> showText p <> " " <> smtType (kindOf p) <> ")")  ps) <> ")"

               restrictions = [concatMap (\(_, p) -> kindRestrictions (showText p) (kindOf p)) l | l <- groupBy (\(q1, _) (q2, _) -> q1 == q2) params]

               body tabAmnt
                 | null constTables
                 , null nonConstTables
                 , Just e <- simpleBody (map (, Nothing) constBindings ++ svBindings) out
                 = tab <> e
                 | True
                 = T.intercalate "\n" $ map (tab <>)  $  [mkLet sv  | sv <- constBindings]
                                                       ++ [mkTable t | t  <- constTables]
                                                       ++ walk svBindings nonConstTables
                                                       ++ [shift <> showText out <> T.replicate totalClose ")"]

                 where tab  = T.replicate tabAmnt " "

                       mkBind l r   = shift <> "(let ((" <> l <> " " <> r <> "))"
                       mkLet (s, v) = mkBind (showText s) v

                       -- Align according to level.
                       shift = T.replicate (24 + 16 * (fromMaybe 0 level - 1)) " "

                       mkTable (((i, ak, rk), elts), _) = mkBind nm (lambdaTable (T.map (const ' ') nm) ak rk elts)
                          where nm = tableName i

                       totalClose = length constBindings
                                  + length svBindings
                                  + length constTables
                                  + length nonConstTables

                       walk []  []        = []
                       walk []  remaining = error $ "Data.SBV: Impossible: Ran out of bindings, but tables remain: " ++ show remaining
                       walk (cur@((SV _ nd, _), _) : rest)  remaining =  map (mkTable . snd) ready
                                                                      ++ [mkLocalBind cur]
                                                                      ++ walk rest notReady
                          where (ready, notReady) = partition (\(need, _) -> need < getLLI nd) remaining
                                mkLocalBind (b, lbl) = mkLet b <> trailingComment (T.pack <$> lbl)

               getLLI :: NodeId -> (Int, Int)
               getLLI (NodeId (_, mbl, i)) = (fromMaybe 0 mbl, i)

               -- if we have just one definition returning it, and if the expression itself is simple enough (single-line), simplify
               -- If the line has new-lines we typically don't want to mess with it, but that causes a memory leak
               -- (see https://github.com/LeventErkok/sbv/issues/733), so only do it if we're being verbose for debugging purposes.
               mkPretty = verbose cfg

               simpleBody :: [((SV, T.Text), Maybe String)] -> SV -> Maybe T.Text
               simpleBody [((v, e), Nothing)] o | v == o, not mkPretty || not (T.any (== '\n') e) = Just e
               simpleBody _                   _                                                   = Nothing

               assignments = F.toList (pgmAssignments pgm)

               constants = filter ((`notElem` [falseSV, trueSV]) . fst) consts

               constBindings :: [(SV, T.Text)]
               constBindings = map mkConst constants
                 where mkConst :: (SV, CV) -> (SV, T.Text)
                       mkConst (sv, cv) = (sv, cvToSMTLibWith (solverRoundingMode cfg) cv)

               svBindings :: [((SV, T.Text), Maybe String)]
               svBindings = map mkAsgn assignments
                 where mkAsgn (sv, e@(SBVApp (Label l) _)) = ((sv, converter e), Just l)
                       mkAsgn (sv, e)                      = ((sv, converter (guardCall sv e)), Nothing)

                       converter = cvtExp cfg curProgInfo tableMap constants assignments

               -- Z3 uses ite to control recursive unfolding. Simplifying a predicate's
               -- base cases to and/or can erase the last such guard (MergeSort).
               -- Restore it at the result when just one operand needs a self-call.
               -- Only change the SMT rendering, leaving the termination check alone.
               guardCall sv e@(SBVApp op [a, b])
                 | sv == out, expectedKind == KBool, op == And || op == Or
                 , Just f <- self, f `elem` allOps
                 = let calls = foldl' (track f) Set.empty assignments
                       branch c r | op == And = SBVApp Ite [c, r, falseSV]
                                  | True      = SBVApp Ite [c, trueSV, r]
                   in case (Set.member a calls, Set.member b calls) of
                        (False, True)  -> branch a b
                        (True,  False) -> branch b a
                        (True,  True)  -> e
                        (False, False) -> e
               guardCall _ e = e

               -- A call under an existing ite branch is already guarded.
               track f seen (sv, SBVApp op args)
                 | op == f || any (`Set.member` seen) deps = Set.insert sv seen
                 | True                                    = seen
                 where deps | op == Ite = take 1 args
                            | True      = args

               out :: SV
               out = case outputs of
                       [o] -> o
                       _   -> bad [ "Unexpected non-singular output"
                                  , "   Saw: " ++ show outputs
                                  ]

               -- Tables are local to this lambda. Constant tables can be bound
               -- immediately, while tables containing symbolic elements must be
               -- introduced after their last element has been defined.
               (tableMap, constTables, nonConstTablesUnindexed) = constructTables consts tbls

               -- Index each non-const table with the largest index of SV it needs
               nonConstTables = [ (maximum ((0, 0) : [getLLI n | SV _ n <- elts]), nct)
                                | nct@((_, elts), _) <- nonConstTablesUnindexed]

               lambdaTable :: T.Text -> Kind -> Kind -> [SV] -> T.Text
               lambdaTable extraSpace ak rk elts = "(lambda ((" <> lv <> " " <> smtType ak <> "))" <> space <> chain 0 elts <> ")"
                 where cnst k i = cvtCV (mkConstCV k (i::Integer))

                       lv = "idx"

                       -- If more than 5 elts, use new-lines
                       long = not (null (drop 5 elts))
                       space
                         | long
                         = "\n                  " <> extraSpace
                         | True
                         = " "

                       chain _ []     = cnst rk 0
                       chain _ [x]    = showText x
                       chain i (x:xs) = "(ite (= " <> lv <> " " <> cnst ak i <> ") "
                                           <> showText x <> space
                                           <> chain (i+1) xs
                                           <> ")"

{- HLint ignore module "Use second" -}
