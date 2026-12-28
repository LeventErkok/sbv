-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Control.Query
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Querying a solver interactively.
-----------------------------------------------------------------------------

{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE NamedFieldPuns      #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-orphans #-}

module Data.SBV.Control.Query (
       send, ask, retrieveResponse
     , CheckSatResult(..), checkSat, checkSatUsing, checkSatAssuming, checkSatAssumingWithUnsatisfiableSet
     , getUnsatCore, getProof, getInterpolantMathSAT, getInterpolantZ3, getAbduct, getAbductNext, getAssignment, getOption
     , push, pop, getAssertionStackDepth
     , inNewAssertionStack, echo, caseSplit, resetAssertions, exit, getAssertions, getModel, getSMTResult
     , getOptimizeResult, collectOptimizeResult, getAllSatResult, getUnknownReason, getObservables, ensureSat
     , SMTOption(..), SMTInfoFlag(..), SMTErrorBehavior(..), SMTReasonUnknown(..), SMTInfoResponse(..), getInfo
     , Logic(..), Assignment(..)
     , ignoreExitCode, timeout
     , (|->)
     , mkSMTResult
     , io
     ) where

import Control.Monad          (unless, when)
import Control.Monad.IO.Class (MonadIO)

import Data.IORef (readIORef, writeIORef)

import qualified Data.Map.Strict as M
import qualified Data.Set        as Set
import qualified Data.Text       as T
import qualified Data.Foldable   as F


import Data.Char      (toLower, isControl)
import Data.List      (intercalate, nubBy, partition)
import Data.Maybe     (fromMaybe, maybeToList)
import Data.Function  (on)

import Data.SBV.Core.Data

import Data.SBV.Core.Symbolic (MonadQuery(..), State(..), ModelState(..), incrementInternalCounter, getSV, Inputs(..), ProgInfo(..), objectiveName)

import Data.SBV.SMT.SMT     (OptimizeResult(..))
import Data.SBV.SMT.SMTLib2 (declAssertions, tableInitializer)
import Data.SBV.SMT.SMTLibNames (hasSBVPrefix, isSBVInternalName, isReserved, isTheorySymbol, sbvHiddenName)
import Data.SBV.SMT.Utils   (mergeSExpr)

import Data.SBV.Utils.SExpr

import Data.SBV.Control.Types
import Data.SBV.Control.Utils

import Data.SBV.Utils.Lib       (showText, unBar, barify)
import Data.SBV.Utils.PrettyNum (showNegativeNumber)

-- | An Assignment of a model binding
data Assignment = Assign SVal CV

-- Collect strings appearing, used in 'getOption' only
stringsOf :: SExpr -> [String]
stringsOf (ECon s)           = [s]
stringsOf (ENum (i, _, _))   = [show i]
stringsOf (EReal   r)        = [show r]
stringsOf (EFloat  f)        = [show f]
stringsOf (EFloatingPoint f) = [show f]
stringsOf (EDouble d)        = [show d]
stringsOf (EApp ss)          = concatMap stringsOf ss

-- Sort of a light-hearted show for SExprs, for better consumption at the user level.
serialize :: Bool -> SExpr -> String
serialize removeQuotes = go
  where go (ECon s)           = if removeQuotes then unQuote s else s
        go (ENum (i, _, _))   = T.unpack (showNegativeNumber i)
        go (EReal   r)        = T.unpack (showNegativeNumber r)
        go (EFloat  f)        = T.unpack (showNegativeNumber f)
        go (EDouble d)        = T.unpack (showNegativeNumber d)
        go (EFloatingPoint f) = show f
        go (EApp [x])         = go x
        go (EApp ss)          = "(" ++ unwords (map go ss) ++ ")"

-- | Generalization of 'Data.SBV.Control.getInfo'
getInfo :: (MonadIO m, MonadQuery m) => SMTInfoFlag -> m SMTInfoResponse
getInfo flag = do
    let cmd = "(get-info " <> showText flag <> ")"
        bad = unexpected "getInfo" cmd "a valid get-info response" Nothing

        isAllStatistics AllStatistics = True
        isAllStatistics _             = False

        isAllStat = isAllStatistics flag

        grabAllStat k v = (render k, render v)

        -- we're trying to do our best to get key-value pairs here, but this
        -- is necessarily a half-hearted attempt.
        grabAllStats (EApp xs) = walk xs
           where walk []             = []
                 walk [t]            = [grabAllStat t (ECon "")]
                 walk (t : v : rest) =  grabAllStat t v          : walk rest
        grabAllStats o = [grabAllStat o (ECon "")]

    r <- ask cmd

    parse r bad $ \pe ->
       if isAllStat
          then pure $ Resp_AllStatistics $ grabAllStats pe
          else case pe of
                 ECon "unsupported"                                        -> pure Resp_Unsupported
                 EApp [ECon ":assertion-stack-levels", ENum (i, _, _)]     -> pure $ Resp_AssertionStackLevels i
                 EApp (ECon ":authors" : ns)                               -> pure $ Resp_Authors (map render ns)
                 EApp [ECon ":error-behavior", ECon "immediate-exit"]      -> pure $ Resp_Error ErrorImmediateExit
                 EApp [ECon ":error-behavior", ECon "continued-execution"] -> pure $ Resp_Error ErrorContinuedExecution
                 EApp (ECon ":name" : o)                                   -> pure $ Resp_Name (render (EApp o))
                 EApp (ECon ":reason-unknown" : o)                         -> pure $ Resp_ReasonUnknown (unk o)
                 EApp (ECon ":version" : o)                                -> pure $ Resp_Version (render (EApp o))
                 EApp (ECon s : o)                                         -> pure $ Resp_InfoKeyword s (map render o)
                 _                                                         -> bad r Nothing

  where render = serialize True

        unk [ECon s] | Just d <- getUR s = d
        unk o                            = UnknownOther (render (EApp o))

        getUR s = map toLower (unQuote s) `lookup` [(map toLower k, d) | (k, d) <- unknownReasons]

        -- As specified in Section 4.1 of the SMTLib document. Note that we're adding the
        -- extra timeout as it is useful in this context.
        unknownReasons = [ ("memout",     UnknownMemOut)
                         , ("incomplete", UnknownIncomplete)
                         , ("timeout",    UnknownTimeOut)
                         ]

-- | Generalization of 'Data.SBV.Control.getOption'
getOption :: (MonadIO m, MonadQuery m) => (a -> SMTOption) -> m (Maybe SMTOption)
getOption f = case f undefined of
                 DiagnosticOutputChannel{}   -> askFor "DiagnosticOutputChannel"   ":diagnostic-output-channel"   $ string     DiagnosticOutputChannel
                 ProduceAssertions{}         -> askFor "ProduceAssertions"         ":produce-assertions"          $ bool       ProduceAssertions
                 ProduceAssignments{}        -> askFor "ProduceAssignments"        ":produce-assignments"         $ bool       ProduceAssignments
                 ProduceProofs{}             -> askFor "ProduceProofs"             ":produce-proofs"              $ bool       ProduceProofs
                 ProduceInterpolants{}       -> askFor "ProduceInterpolants"       ":produce-interpolants"        $ bool       ProduceInterpolants
                 ProduceUnsatAssumptions{}   -> askFor "ProduceUnsatAssumptions"   ":produce-unsat-assumptions"   $ bool       ProduceUnsatAssumptions
                 ProduceUnsatCores{}         -> askFor "ProduceUnsatCores"         ":produce-unsat-cores"         $ bool       ProduceUnsatCores
                 ProduceAbducts{}            -> askFor "ProduceAbducts"            ":produce-abducts"             $ bool       ProduceAbducts
                 RandomSeed{}                -> askFor "RandomSeed"                ":random-seed"                 $ integer    RandomSeed
                 ReproducibleResourceLimit{} -> askFor "ReproducibleResourceLimit" ":reproducible-resource-limit" $ integer    ReproducibleResourceLimit
                 SMTVerbosity{}              -> askFor "SMTVerbosity"              ":verbosity"                   $ integer    SMTVerbosity
                 OptionKeyword nm _          -> askFor ("OptionKeyword" ++ nm)     nm                             $ stringList (OptionKeyword nm)
                 SetLogic{}                  -> error "Data.SBV.Query: SMTLib does not allow querying the value of logic!"
                 SetTimeOut{}                -> error "Data.SBV.Query: SMTLib does not allow querying the timeout value!"
                 -- Not to be confused by getInfo, which is totally irrelevant!
                 SetInfo{}                   -> error "Data.SBV.Query: SMTLib does not allow querying value of meta-info!"

  where askFor sbvName smtLibName continue = do
                let cmd = "(get-option " <> T.pack smtLibName <> ")"
                    bad = unexpected ("getOption " ++ sbvName) cmd "a valid option value" Nothing

                r <- ask cmd

                parse r bad $ \case ECon "unsupported" -> pure Nothing
                                    e                  -> continue e (bad r)

        string c (ECon s) _ = pure $ Just $ c s
        string _ e        k = k $ Just ["Expected string, but got: " ++ show (serialize False e)]

        bool c (ENum (0, _, True)) _ = pure $ Just $ c False
        bool c (ENum (1, _, True)) _ = pure $ Just $ c True
        bool _ e                   k = k $ Just ["Expected boolean, but got: " ++ show (serialize False e)]

        integer c (ENum (i, _, _)) _ = pure $ Just $ c i
        integer _ e                k = k $ Just ["Expected integer, but got: " ++ show (serialize False e)]

        -- free format, really
        stringList c e _ = pure $ Just $ c $ stringsOf e

-- | Generalization of 'Data.SBV.Control.getUnknownReason'
getUnknownReason :: (MonadIO m, MonadQuery m) => m SMTReasonUnknown
getUnknownReason = do ru <- getInfo ReasonUnknown
                      case ru of
                        Resp_Unsupported     -> pure $ UnknownOther "Solver responded: Unsupported."
                        Resp_ReasonUnknown r -> pure r
                        -- Shouldn't happen, but just in case:
                        _                    -> error $ "Unexpected reason value received: " ++ show ru

-- | Generalization of 'Data.SBV.Control.ensureSat'
ensureSat :: (MonadIO m, MonadQuery m) => m ()
ensureSat = do cfg <- getConfig
               cs <- checkSatUsing $ satCmd cfg
               case cs of
                 Sat    -> pure ()
                 DSat{} -> pure ()
                 Unk    -> do s <- getUnknownReason
                              error $ unlines [ ""
                                              , "*** Data.SBV.ensureSat: Solver reported Unknown!"
                                              , "*** Reason: " ++ show s
                                              ]
                 Unsat  -> error "Data.SBV.ensureSat: Solver reported Unsat!"

-- | Generalization of 'Data.SBV.Control.getSMTResult'
getSMTResult :: (MonadIO m, MonadQuery m) => m SMTResult
getSMTResult = do cfg <- getConfig
                  cs  <- checkSat
                  case cs of
                    Unsat  -> Unsatisfiable cfg   <$> getUnsatCoreIfRequested
                    Sat    -> getSatResult cfg
                    DSat p -> DeltaSat      cfg p <$> getModel
                    Unk    -> Unknown       cfg   <$> getUnknownReason

-- A concrete witness need not attain the optimum. Check the objectives
-- before exposing it as an ordinary model, also under caseSplit assumptions.
getSatResult :: (MonadIO m, MonadQuery m) => SMTConfig -> m SMTResult
getSatResult cfg = do
  QueryState{queryObjectives = objectives} <- getQueryState
  if null objectives
     then Satisfiable cfg <$> getModel
     else classifyModel cfg <$> getModelWithObjectives

-- | A strict bound or an infinite optimum requires an extension field.
classifyModel :: SMTConfig -> SMTModel -> SMTResult
classifyModel cfg m
  | any isExt (modelObjectives m) = SatExtField cfg m
  | True                          = Satisfiable cfg m
  where isExt (_, v) = not $ isRegularCV v

-- | Generalization of 'Data.SBV.Control.getOptimizeResult'.
getOptimizeResult :: (MonadIO m, MonadQuery m) => OptimizeStyle -> m OptimizeResult
getOptimizeResult style = do
  cfg <- getConfig
  when (optimizeValidateConstraints cfg) $
    error "Data.SBV.getOptimizeResult: Cannot replay an interactive query to validate constraints. Use optimizeWith or disable optimizeValidateConstraints."

  -- A pop clears Z3's search state, including any remaining Pareto fronts,
  -- but does not restore the priority. Ordinary checks must use lex again.
  result <- inNewAssertionStack (collectOptimizeResult style)
  send True "(set-option :opt.priority lex)"
  -- Even if pop reasserted table initializers, direct model reads must
  -- still explain how to access the optimization results.
  State{rModelState} <- queryState
  io $ writeIORef rModelState AfterOptimize
  pure result

-- | Run a search over already registered objectives. Both optimizeWith and
-- getOptimizeResult enter with the default lexicographic priority.
collectOptimizeResult :: (MonadIO m, MonadQuery m) => OptimizeStyle -> m OptimizeResult
collectOptimizeResult style = do
  QueryState{queryObjectives = objectives} <- getQueryState
  when (null objectives) $
    error $ unlines [ ""
                    , "*** Data.SBV: Unsupported call to optimize when no objectives are present."
                    , "*** Use \"sat\" for plain satisfaction"
                    ]
  case style of
    Lexicographic -> LexicographicResult <$> getSMTResult
    Independent   -> do send True "(set-option :opt.priority box)"
                        IndependentResult <$> getIndependentOptResults objectives
    Pareto limit  -> do send True "(set-option :opt.priority pareto)"
                        ParetoResult <$> getParetoOptResults limit

getModelWithObjectives :: (MonadIO m, MonadQuery m) => m SMTModel
getModelWithObjectives = do objectiveValues <- getObjectiveValues
                            m <- getModel
                            pure m {modelObjectives = objectiveValues}

getIndependentOptResults :: (MonadIO m, MonadQuery m) => [Objective (SV, SV)] -> m [(String, SMTResult)]
getIndependentOptResults objectives = do
  cfg <- getConfig
  let same r = [(objectiveName o, r) | o <- objectives]
      collect = do
        -- Z3 numbers models by objective, with just one for each soft group.
        -- Even a softConstrain before the first named goal can shift the indices.
        info <- getObjectiveInfo
        -- Each independent optimum belongs only to its own model. An
        -- unbounded goal must not hide a finite model for another goal.
        let indices = M.fromList [(k, (i, v)) | (i, (k, v)) <- zip [0..] info]
            grab (i, v) = do m <- getModelAtIndex (Just i)
                             pure $ classifyModel cfg m{modelObjectives = maybeToList v}
        when (M.size indices /= length info) $
          error "Data.SBV: Ambiguous objective names in independent optimization."
        models <- traverse grab indices
        let result o = case M.lookup (key o) models of
                         Just r  -> (objectiveName o, r)
                         Nothing -> error $ "Data.SBV: Missing independent model for " ++ objectiveName o
        pure $ map result objectives
  checkSat >>= \case
    Unsat  -> same . Unsatisfiable cfg <$> getUnsatCoreIfRequested
    Sat    -> collect
    DSat{} -> collect
    Unk    -> same . Unknown cfg <$> getUnknownReason
  where key (Minimize _ (_, v))                     = Just (show v)
        key (Maximize _ (_, v))                     = Just (show v)
        key (AssertWithPenalty _ _ DefaultPenalty)  = Nothing
        key (AssertWithPenalty _ _ (Penalty _ grp)) = unBar <$> grp

-- A final Unknown records an interrupted enumeration. The flag only
-- indicates that the caller's limit was reached.
getParetoOptResults :: (MonadIO m, MonadQuery m) => Maybe Int -> m (Bool, [SMTResult])
getParetoOptResults limit = do
  cfg <- getConfig
  let loop (Just n) acc | n <= 0 = pure (True, reverse acc)
      loop remaining acc = do
        let more = do m <- getModelWithObjectives
                      loop (subtract 1 <$> remaining) (classifyModel cfg m : acc)
        checkSat >>= \case
          Unsat  -> pure (False, reverse acc)
          Sat    -> more
          DSat{} -> more
          Unk    -> do reason <- getUnknownReason
                       pure (False, reverse (Unknown cfg reason : acc))
  loop limit []

-- | Generalization of 'Data.SBV.Control.checkSatAssuming'
checkSatAssuming :: (MonadIO m, MonadQuery m) => [SBool] -> m CheckSatResult
checkSatAssuming sBools = fst <$> checkSatAssumingHelper False sBools

-- | Generalization of 'Data.SBV.Control.checkSatAssumingWithUnsatisfiableSet'
checkSatAssumingWithUnsatisfiableSet :: (MonadIO m, MonadQuery m) => [SBool] -> m (CheckSatResult, Maybe [SBool])
checkSatAssumingWithUnsatisfiableSet = checkSatAssumingHelper True

-- | Helper for the two variants of checkSatAssuming we have. Internal only.
checkSatAssumingHelper :: (MonadIO m, MonadQuery m) => Bool -> [SBool] -> m (CheckSatResult, Maybe [SBool])
checkSatAssumingHelper getAssumptions sBools = do
        -- sigh.. SMT-Lib requires the values to be literals only. So, create proxies.
        let mkAssumption st = do swsOriginal <- mapM (\sb -> do sv <- sbvToSV st sb
                                                                pure (sv, sb)) sBools

                                 -- drop duplicates and trues
                                 let swbs = [p | p@(sv, _) <- nubBy ((==) `on` fst) swsOriginal, sv /= trueSV]

                                 -- get a unique proxy name for each
                                 uniqueSWBs <- mapM (\(sv, sb) -> do unique <- incrementInternalCounter st
                                                                     pure (sv, (unique, sb))) swbs

                                 let translate (sv, (unique, sb)) = (nm, decls, (proxy, sb))
                                        where nm    = show sv
                                              proxy = sbvHiddenName ("assumption." ++ nm ++ "." ++ show unique)
                                              decls = [ "(declare-const " ++ proxy ++ " Bool)"
                                                      , "(assert (= " ++ proxy ++ " " ++ nm ++ "))"
                                                      ]

                                 pure $ map translate uniqueSWBs

        assumptions <- inNewContext mkAssumption

        -- Make sure no infinite value is in play. We check this without the assumptions, which is stricter than
        -- necessary. Note that we must do this after the assumptions are processed, as they can refer to such values.
        checkInfiniteCases

        let (origNames, declss, proxyMap) = unzip3 assumptions

        let cmd = "(check-sat-assuming (" <> T.pack (unwords (map fst proxyMap)) <> "))"
            bad = unexpected "checkSatAssuming" cmd "one of sat/unsat/unknown"
                           $ Just [ "Make sure you use:"
                                  , ""
                                  , "       setOption $ ProduceUnsatAssumptions True"
                                  , ""
                                  , "to tell the solver to produce unsat assumptions."
                                  ]

        mapM_ (send True . T.pack) $ concat declss
        r <- ask cmd

        result <- parse r bad $ \case ECon "sat"     -> pure Sat
                                      ECon "unsat"   -> pure Unsat
                                      ECon "unknown" -> pure Unk
                                      _              -> bad r Nothing
        recordCheckSatResult result
        assumptionsUsed <- if result == Unsat && getAssumptions
                           then Just <$> getUnsatAssumptions origNames proxyMap
                           else pure Nothing
        pure (result, assumptionsUsed)

-- | Generalization of 'Data.SBV.Control.getAssertionStackDepth'
getAssertionStackDepth :: (MonadIO m, MonadQuery m) => m Int
getAssertionStackDepth = queryAssertionStackDepth <$> getQueryState

-- | Upon a pop, we need to restore all arrays and tables. See: http://github.com/LeventErkok/sbv/issues/374
restoreTablesAndArrays :: (MonadIO m, MonadQuery m) => m ()
restoreTablesAndArrays = do st <- queryState

                            tCount <- M.size  <$> (io . readIORef) (rtblMap   st)

                            let inits = map tableInitializer [0 .. tCount - 1]

                            case inits of
                              []  -> pure ()   -- Nothing to do
                              [x] -> send True $ "(assert " <> x <> ")"
                              xs  -> send True $ "(assert (and " <> T.unwords xs <> "))"

-- | Upon a pop, we need to put back the assertions that came with the declarations made in the popped frames: The
-- restrictions on the values of the declared names (for instance, a Rational must be a ratio of integers),
-- and the definitions of transitive closures. The declarations themselves are global, so they survive the pop, and without
-- these assertions the names would be free to take values that do not belong to their types. The argument is the depth after the pop.
restoreDeclAssertions :: (MonadIO m, MonadQuery m) => Int -> m ()
restoreDeclAssertions depth = do
        QueryState{queryDeclAssertions} <- getQueryState

        let (lost, kept) = partition ((> depth) . fst) queryDeclAssertions
            asserts      = concatMap snd (reverse lost)

        mapM_ (send True) asserts

        -- They now live at the current depth. Nothing can remove them from the bottom, except for a reset, which handles this itself.
        modifyQueryState $ \s -> s{queryDeclAssertions = [(depth, asserts) | depth > 0, not (null asserts)] ++ kept}

-- | Upon a reset, we need to put back the assertions that came with all the declarations made so far, for the
-- same reason as in 'restoreDeclAssertions'.
restoreAllDeclAssertions :: (MonadIO m, MonadQuery m) => m ()
restoreAllDeclAssertions = do
        st <- queryState

        asserts <- io $ do inps     <- readIORef (rinps st)
                           uis      <- readIORef (rUIMap st)
                           defs     <- readIORef (rDefns st)
                           progInfo <- readIORef (rProgInfo st)

                           let svs = map getSV $ F.toList (userInputs inps) ++ F.toList (internInputs inps)

                           pure $  mergeSExpr (declAssertions progInfo svs (M.toAscList (M.withoutKeys uis (M.keysSet defs))))
                                -- The constraints that define the values we created
                                ++ ["(assert " <> showText sv <> ")" | sv <- progDefinitions progInfo]

        mapM_ (send True) asserts

        modifyQueryState $ \s -> s{queryDeclAssertions = []}

-- | Generalization of 'Data.SBV.Control.inNewAssertionStack'
inNewAssertionStack :: (MonadIO m, MonadQuery m) => m a -> m a
inNewAssertionStack q = do push 1
                           r <- q
                           pop 1
                           pure r

-- | Generalization of 'Data.SBV.Control.push'
push :: (MonadIO m, MonadQuery m) => Int -> m ()
push i
 | i <= 0 = error $ "Data.SBV: push requires a strictly positive level argument, received: " ++ show i
 | True   = do depth <- getAssertionStackDepth
               send True $ "(push " <> showText i <> ")"
               modifyQueryState $ \s -> s{queryAssertionStackDepth = depth + i}

-- | Generalization of 'Data.SBV.Control.pop'
pop :: (MonadIO m, MonadQuery m) => Int -> m ()
pop i
 | i <= 0 = error $ "Data.SBV: pop requires a strictly positive level argument, received: " ++ show i
 | True   = do depth <- getAssertionStackDepth
               if i > depth
                  then error $ "Data.SBV: Illegally trying to pop " ++ shl i ++ ", at current level: " ++ show depth
                  else do QueryState{queryConfig} <- getQueryState
                          if not (supportsGlobalDecls (capabilities (solver queryConfig)))
                             then error $ unlines [ ""
                                                  , "*** Data.SBV: Backend solver does not support global-declarations."
                                                  , "***           Hence, calls to 'pop' are not supported."
                                                  , "***"
                                                  , "*** Request this as a feature for the underlying solver!"
                                                  ]
                             else do send True $ "(pop " <> showText i <> ")"
                                     restoreTablesAndArrays
                                     modifyQueryState $ \s -> s{queryAssertionStackDepth = depth - i}
                                     restoreDeclAssertions (depth - i)
   where shl 1 = "one level"
         shl n = show n ++ " levels"

-- | Generalization of 'Data.SBV.Control.caseSplit'
caseSplit :: (MonadIO m, MonadQuery m) => Bool -> [(String, SBool)] -> m (Maybe (String, SMTResult))
caseSplit printCases cases = do cfg <- getConfig
                                go cfg (cases ++ [("Coverage", sNot (sOr (map snd cases)))])
  where msg = when printCases . io . putStrLn

        go _ []            = pure Nothing
        go cfg ((n,c):ncs) = do let notify s = msg $ "Case " ++ n ++ ": " ++ s

                                notify "Starting"
                                r <- checkSatAssuming [c]

                                case r of
                                  Unsat    -> do notify "Unsatisfiable"
                                                 go cfg ncs

                                  Sat      -> do notify "Satisfiable"
                                                 res <- getSatResult cfg
                                                 pure $ Just (n, res)

                                  DSat mbP -> do notify $ "Delta satisfiable" ++ maybe "" (" (precision: " ++) mbP
                                                 res <- DeltaSat cfg mbP <$> getModel
                                                 pure $ Just (n, res)

                                  Unk      -> do notify "Unknown"
                                                 res <- Unknown cfg <$> getUnknownReason
                                                 pure $ Just (n, res)

-- | Generalization of 'Data.SBV.Control.resetAssertions'
resetAssertions :: (MonadIO m, MonadQuery m) => m ()
resetAssertions = do send True "(reset-assertions)"
                     modifyQueryState $ \s -> s{ queryAssertionStackDepth = 0 }

                     -- Make sure we restore tables and arrays after resetAssertions: See: https://github.com/LeventErkok/sbv/issues/535
                     restoreTablesAndArrays

                     -- Likewise for the assertions that came with the declarations
                     restoreAllDeclAssertions

                     -- Z3 also drops the objectives and their tracker equalities.
                     QueryState{queryObjectives} <- getQueryState
                     registerObjectives queryObjectives

-- | Generalization of 'Data.SBV.Control.echo'
echo :: (MonadIO m, MonadQuery m) => String -> m ()
echo s = do let cmd = "(echo \"" <> T.pack (concatMap sanitize s) <> "\")"

            -- we send the command, but otherwise ignore the response
            -- note that 'send True/False' would be incorrect here. 'send True' would
            -- require a success response. 'send False' would fail to consume the
            -- output. But 'ask' does the right thing! It gets "some" response,
            -- and forgets about it immediately.
            _ <- ask cmd

            pure ()
  where sanitize '"'  = "\"\""  -- quotes need to be duplicated
        sanitize c    = [c]

-- | Generalization of 'Data.SBV.Control.exit'
exit :: (MonadIO m, MonadQuery m) => m ()
exit = do send True "(exit)"
          modifyQueryState $ \s -> s{queryAssertionStackDepth = 0}

-- A solver can retain a stale core or proof even after reset-assertions.
-- Do not ask for either unless this assertion stack was checked and unsat.
requireUnsat :: (MonadIO m, MonadQuery m) => String -> m ()
requireUnsat caller = do
  State{rModelState} <- queryState
  io (readIORef rModelState) >>= \case
    Checked Unsat -> pure ()
    _             -> error $ "Data.SBV." ++ caller ++ ": Call checkSat or checkSatAssuming first and make sure it returns Unsat.\n"

-- | Generalization of 'Data.SBV.Control.getUnsatCore'
getUnsatCore :: (MonadIO m, MonadQuery m) => m [String]
getUnsatCore = do
        requireUnsat "getUnsatCore"
        let cmd = "(get-unsat-core)" :: T.Text
            bad = unexpected "getUnsatCore" cmd "an unsat-core response"
                           $ Just [ "Make sure you use:"
                                  , ""
                                  , "       setOption $ ProduceUnsatCores True"
                                  , ""
                                  , "so the solver will be ready to compute unsat cores,"
                                  , "and that the last satisfiability check returned Unsat."
                                  , ""
                                  , "If using z3, you might also optionally want to set:"
                                  , ""
                                  , "       setOption $ OptionKeyword \":smt.core.minimize\" [\"true\"]"
                                  , ""
                                  , "to make sure the unsat core doesn't have irrelevant entries,"
                                  , "though this might incur a performance penalty."


                                  ]

        r <- ask cmd

        -- Z3 includes assumption literals in the core. Their proxies are
        -- private, and checkSatAssumingWithUnsatisfiableSet reports the originals.
        maybe (bad r Nothing) (pure . filter (not . hasSBVPrefix)) (parseSymbolList r)

-- | Retrieve the unsat core if it was asked for in the configuration
getUnsatCoreIfRequested :: (MonadIO m, MonadQuery m) => m (Maybe [String])
getUnsatCoreIfRequested = do
        cfg <- getConfig
        if or [b | ProduceUnsatCores b <- solverSetOptions cfg]
           then Just <$> getUnsatCore
           else pure Nothing

-- | Generalization of 'Data.SBV.Control.getProof'
getProof :: (MonadIO m, MonadQuery m) => m String
getProof = do
        requireUnsat "getProof"
        let cmd = "(get-proof)" :: T.Text
            bad = unexpected "getProof" cmd "a get-proof response"
                           $ Just [ "Make sure you use:"
                                  , ""
                                  , "       setOption $ ProduceProofs True"
                                  , ""
                                  , "to make sure the solver is ready for producing proofs,"
                                  , "and that there is a proof by first issuing a 'checkSat' call."
                                  ]


        r <- ask cmd

        -- we only care about the fact that we can parse the output, so the
        -- result of parsing is ignored.
        parse r bad $ \_ -> pure r

-- | Generalization of 'Data.SBV.Control.getInterpolantMathSAT'. Use this version with MathSAT.
getInterpolantMathSAT :: (MonadIO m, MonadQuery m) => [String] -> m String
getInterpolantMathSAT fs
  | null fs
  = error "SBV.getInterpolantMathSAT requires at least one marked constraint, received none!"
  | True
  = do requireUnsat "getInterpolantMathSAT"
       let bar s = '|' : s ++ "|"
           cmd = "(get-interpolant (" <> T.pack (unwords (map bar fs)) <> "))"
           bad = unexpected "getInterpolant" cmd "a get-interpolant response"
                          $ Just [ "Make sure you use:"
                                 , ""
                                 , "       setOption $ ProduceInterpolants True"
                                 , ""
                                 , "to make sure the solver is ready for producing interpolants,"
                                 , "and that you have used the proper attributes using the"
                                 , "constrainWithAttribute function."
                                 ]

       r <- ask cmd

       parse r bad $ \e -> pure $ serialize False e


-- | Generalization of 'Data.SBV.Control.getAbduct'.
getAbduct :: (SolverContext m, MonadIO m, MonadQuery m) => Maybe String -> String -> SBool -> m String
getAbduct mbGrammar defName b = do
   s <- inNewContext (`sbvToSV` b)
   let cmd = "(get-abduct " <> T.pack defName <> " " <> showText s <> T.pack (fromMaybe "" mbGrammar) <> ")"
   askAbduct "getAbduct" cmd

-- | Generalization of 'Data.SBV.Control.getAbductNext'.
getAbductNext :: (MonadIO m, MonadQuery m) => m String
getAbductNext = do
   State{rModelState} <- queryState
   io (readIORef rModelState) >>= \case
     HasAbduct -> askAbduct "getAbductNext" "(get-abduct-next)"
     _         -> error "Data.SBV.getAbductNext: Call getAbduct and obtain an abduct in the current context first.\n"

askAbduct :: (MonadIO m, MonadQuery m) => String -> T.Text -> m String
askAbduct caller cmd = do
   r <- ask cmd
   let bad = unexpected caller cmd "an abduct response" Nothing
   parse r bad $ \e -> do
     State{rModelState} <- queryState
     io $ writeIORef rModelState (abductState e)
     inputs <- F.toList <$> getTopLevelInputs
     pure $ displayAbduct inputs r

-- Replace free input symbols only in the body. Keep the solver spelling
-- when a user name would be ambiguous or captured by a local binder.
displayAbduct :: [NamedSymVar] -> String -> String
displayAbduct inputs r
  | Just term@(App [Atom "define-fun", nm, App [], ty, body]) <- parseSMTTerm r
  = let used = Set.fromList (symbols term)
    in renderSMTTerm $ App [Atom "define-fun", nm, App [], ty, rename (names used) body]
  | True
  = r
  where symbols (Atom a) = [unBar a]
        symbols (App ts) = concatMap symbols ts

        names used = M.fromList [(show sv, barify n) | NamedSymVar sv name <- inputs, let n = T.unpack name
                                                     , not (null n || isReserved n || isTheorySymbol n || Set.member n used)
                                                     , not (any (\c -> isControl c || c == '|' || c == '\\') n)]

        rename env (Atom a) = Atom (M.findWithDefault a (unBar a) env)
        rename env (App [op@(Atom f), App bs, body])
          | f `elem` ["let", "exists", "forall", "lambda"]
          = let bound = [unBar b | App [Atom b, _] <- bs]
                rhs (App [b, v]) | f == "let" = App [b, rename env v]
                rhs binding                   = binding
            in App [op, App (map rhs bs), rename (foldr M.delete env bound) body]
        rename _ t@(App (Atom "match":_)) = t
        rename env (App ts)               = App (map (rename env) ts)

-- | Generalization of 'Data.SBV.Control.getInterpolantZ3'. Use this version with Z3.
getInterpolantZ3 :: (MonadIO m, MonadQuery m) => [SBool] -> m String
getInterpolantZ3 fs
  | length fs < 2
  = error $ "SBV.getInterpolantZ3 requires at least two booleans, received: " ++ show fs
  | True
  = do ss <- let fAll []     sofar = pure $ reverse sofar
                 fAll (b:bs) sofar = do sv <- inNewContext (`sbvToSV` b)
                                        fAll bs (sv : sofar)
             in fAll fs []

       let cmd = "(get-interpolant " <> T.pack (unwords (map show ss)) <> ")"
           bad = unexpected "getInterpolant" cmd "a get-interpolant response" Nothing

       r <- ask cmd

       parse r bad $ \e -> pure $ serialize False e

-- | Generalization of 'Data.SBV.Control.getAssertions'
getAssertions :: (MonadIO m, MonadQuery m) => m [String]
getAssertions = do
        let cmd = "(get-assertions)" :: T.Text
            bad = unexpected "getAssertions" cmd "a get-assertions response"
                           $ Just [ "Make sure you use:"
                                  , ""
                                  , "       setOption $ ProduceAssertions True"
                                  , ""
                                  , "to make sure the solver is ready for producing assertions."
                                  ]

            render = serialize False

        r <- ask cmd

        parse r bad $ \pe -> case pe of
                                EApp xs -> pure $ map render xs
                                _       -> pure [render pe]

-- | Generalization of 'Data.SBV.Control.getAssignment'
getAssignment :: (MonadIO m, MonadQuery m) => m [(String, Bool)]
getAssignment = do
        requireModel "getAssignment"
        let cmd = "(get-assignment)" :: T.Text
            bad = unexpected "getAssignment" cmd "a get-assignment response"
                           $ Just [ "Make sure you use:"
                                  , ""
                                  , "       setOption $ ProduceAssignments True"
                                  , ""
                                  , "to make sure the solver is ready for producing assignments,"
                                  , "and that there is a model by first issuing a 'checkSat' call."
                                  ]

        r <- ask cmd
        -- Z3 also reports the Boolean nodes behind named constraints.
        -- A user can legitimately name a constraint "s999".
        State{rUsedLbls} <- queryState
        labels <- io $ readIORef rUsedLbls
        let visible (n, _) = Set.member n labels || not (isSBVInternalName n || hasSBVPrefix n)
        maybe (bad r Nothing) (pure . filter visible) (parseAssignments r)

-- | Make an assignment. The type 'Assignment' is abstract, the result is typically passed
-- to 'mkSMTResult':
--
-- @ mkSMTResult [ a |-> 332
--             , b |-> 2.3
--             , c |-> True
--             ]
-- @
--
-- End users should use 'getModel' for automatically constructing models from the current solver state.
-- However, an explicit 'Assignment' might be handy in complex scenarios where a model needs to be
-- created manually.
infix 1 |->
(|->) :: SymVal a => SBV a -> a -> Assignment
SBV a |-> v = case literal v of
                SBV (SVal _ (Left cv)) -> Assign a cv
                r                      -> error $ "Data.SBV: Impossible happened in |->: Cannot construct a CV with literal: " ++ show r

-- | Generalization of 'Data.SBV.Control.mkSMTResult'
-- NB. This function does not allow users to create interpretations for UI-Funs. But that's
-- probably not a good idea anyhow. Also, if you use the 'validateModel' or 'optimizeValidateConstraints' features, SBV will
-- fail on models returned via this function.
mkSMTResult :: (MonadIO m, MonadQuery m) => [Assignment] -> m SMTResult
mkSMTResult asgns = do
             QueryState{queryConfig} <- getQueryState
             inps <- F.toList <$> getTopLevelInputs

             let grabValues st = do let extract (Assign s n) = sbvToSV st (SBV s) >>= \sv -> pure (sv, n)

                                    modelAssignment <- mapM extract asgns

                                    -- sanity checks
                                    --     - All existentials should be given a value
                                    --     - No duplicates
                                    --     - No bindings to vars that are not inputs
                                    let userSS = map fst modelAssignment

                                        missing, extra, dup :: [String]
                                        missing = [T.unpack n | NamedSymVar s n <- inps, s `notElem` userSS]
                                        extra   = [show s | s <- userSS, s `notElem` map getSV inps]
                                        dup     = let walk []     = []
                                                      walk (n:ns)
                                                        | n `elem` ns = show n : walk (filter (/= n) ns)
                                                        | True        = walk ns
                                                  in walk userSS

                                    unless (null (missing ++ extra ++ dup)) $ do

                                          let misTag = "***   Missing inputs"
                                              dupTag = "***   Duplicate bindings"
                                              extTag = "***   Extra bindings"

                                              maxLen = maximum $  0
                                                                : [length misTag | not (null missing)]
                                                               ++ [length extTag | not (null extra)]
                                                               ++ [length dupTag | not (null dup)]

                                              align s = s ++ replicate (maxLen - length s) ' ' ++ ": "

                                          error $ unlines $ [""
                                                            , "*** Data.SBV: Query model construction has a faulty assignment."
                                                            , "***"
                                                            ]
                                                         ++ [ align misTag ++ intercalate ", "  missing | not (null missing)]
                                                         ++ [ align extTag ++ intercalate ", "  extra   | not (null extra)  ]
                                                         ++ [ align dupTag ++ intercalate ", "  dup     | not (null dup)    ]
                                                         ++ [ "***"
                                                            , "*** Data.SBV: Check your query result construction!"
                                                            ]

                                    let findName s = case [T.unpack nm | NamedSymVar i nm <- inps, s == i] of
                                                        [nm] -> nm
                                                        []   -> error "*** Data.SBV: Impossible happened: Cannot find " ++ show s ++ " in the input list"
                                                        nms  -> error $ unlines [ ""
                                                                                , "*** Data.SBV: Impossible happened: Multiple matches for: " ++ show s
                                                                                , "***   Candidates: " ++ unwords nms
                                                                                ]

                                    pure [(findName s, n) | (s, n) <- modelAssignment]

             assocs <- inNewContext grabValues

             let m = SMTModel { modelObjectives = []
                              , modelBindings   = Nothing
                              , modelAssocs     = assocs
                              , modelUIFuns     = []
                              , modelUIBindings = Nothing
                              }

             pure $ Satisfiable queryConfig m
