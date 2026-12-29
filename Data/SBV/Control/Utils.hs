-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.Control.Utils
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Query related utils.
-----------------------------------------------------------------------------

{-# LANGUAGE BangPatterns           #-}
{-# LANGUAGE FlexibleInstances      #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE InstanceSigs           #-}
{-# LANGUAGE LambdaCase             #-}
{-# LANGUAGE NamedFieldPuns         #-}
{-# LANGUAGE OverloadedStrings      #-}
{-# LANGUAGE RankNTypes             #-}
{-# LANGUAGE ScopedTypeVariables    #-}
{-# LANGUAGE TupleSections          #-}
{-# LANGUAGE TypeApplications       #-}
{-# LANGUAGE ViewPatterns           #-}

{-# OPTIONS_GHC -Wall -Werror -Wno-orphans #-}

module Data.SBV.Control.Utils (
       io
     , ask, send, requireModel, getValue, getFunction
     , getValueCV, getUICVal, getUIFunCVAssoc, getUnsatAssumptions
     , SMTFunction(..), getQueryState, modifyQueryState, getConfig, getObjectives, getUIs
     , getSBVAssertions, getObservables
     , checkSat, checkSatUsing, recordCheckSatResult, recordRawResult, abductState, checkInfiniteCases, getAllSatResult
     , getAssertionStackDepth, push, pop, inNewAssertionStack, restoreTablesAndArrays, restoreDefinitionAssertions
     , inNewContext, freshVar, freshVar_, sObserve
     , getTopLevelInputs, parse, unexpected
     , timeout, queryDebug, retrieveResponse, runProofOn, executeQuery
     , registerObjectives, getObjectiveValues, getObjectiveInfo, getModel, getModelAtIndex
     ) where

import Data.List  (sortOn, partition, groupBy, intercalate, isPrefixOf, isSuffixOf, nub, genericReplicate, mapAccumL)

import Data.Char      (chr, ord, isPunctuation, isSpace, isDigit, isHexDigit)
import Data.Function  (on)
import Data.Bifunctor (first)

import Data.Proxy

import qualified Data.Foldable      as F (toList, for_)
import qualified Data.Map.Strict    as Map
import qualified Data.Set           as Set  (Set, empty, fromList, member, toAscList)
import qualified Data.Sequence      as S
import qualified Data.Text          as T

import Control.Monad            (join, unless, zipWithM, when, replicateM)
import Control.Monad.IO.Class   (MonadIO, liftIO)
import Control.Monad.Trans      (lift)
import Control.Monad.Reader     (runReaderT)

import Data.Maybe (isNothing, isJust, mapMaybe, listToMaybe)

import Data.IORef (readIORef, writeIORef, IORef, newIORef, modifyIORef')

import Data.Time (getZonedTime)

import Data.SBV.Core.Data     ( SV(..), trueSV, falseSV, CV(..), trueCV, falseCV, SBV, sbvToSV, kindOf, Kind(..)
                              , HasKind(..), mkConstCV, CVal(..), SMTResult(..)
                              , NamedSymVar, SMTConfig(..), SMTModel(..)
                              , QueryState(..), SVal(..), cache
                              , newExpr, SBVExpr(..), Op(..), SBV(..)
                              , SolverContext(..), SBool, Objective(..), SolverCapabilities(..), capabilities
                              , Result(..), SMTProblem(..), trueSV, SymVal(..), SBVPgm(..), Solver(..), SMTSolver(..), SBVRunMode(..)
                              , SBVType(..), forceSVArg
                              , RCSet(..), QuantifiedBool(..), ArrayModel(..), SInfo(..), getSInfo
                              , GeneralizedCV(..), ExtCV(..)
                              )

import Data.SBV.Core.Symbolic ( IncState(..), IncMode(..), lookupCachedSV, withNewIncState, recordObservable, State(..), svToSV, symbolicEnv, SymbolicT, ADTOp(..), SeqOp(..)
                              , MonadQuery(..), QueryContext(..), VarContext(..), ModelState(..)
                              , registerLabel, svMkSymVar, validationRequested, checkMeasureContext
                              , isSafetyCheckingIStage, isSetupIStage, isRunIStage, IStage(..), QueryT(..)
                              , extractSymbolicSimulationState, MonadSymbolic(..)
                              , UserInputs, getSV, NamedSymVar(..), lookupInput, getUserName, getUserName'
                              , Name, Inputs(..), ProgInfo(..)
                              , mustIgnoreVar, newInternalVariable, Penalty(..), smtLibPgmText, registerKind, mkNewState
                              , Unchecked(..)
                              )

import Data.SBV.Core.AlgReals    (mergeAlgReals, AlgReal(..), RealPoint(..), isExactRational)
import Data.SBV.Core.SizedFloats (fpZero, fpFromInteger, fpFromFloat, fpFromDouble)
import Data.SBV.Core.Kind        (showBaseKind, smtType, hasUninterpretedSorts, containsFloats, containsRationalIn, substituteADTVars, adtDefinitions, modelFieldKind)
import Data.SBV.Core.Concrete    (maxSMTChar, setNonElements)
import Data.SBV.Core.Operations  (svNot, svNotEqual, svOr, svEqual, svStrongEqual, svInteger)

import Data.SBV.SMT.SMT     (showModel, parseCVs, SatModel, AllSatResult(..), allSatTracksFunction, allSatFunctionNotes, OptimizeResult(..))
import Data.SBV.SMT.SMTLib  (toIncSMTLib, toSMTLib)
import Data.SBV.SMT.SMTLib2 (IncCommand(..), renderInc, setSMTOption, declAssertions, smtAssert, tableInitializer, definitionAssertions)
import Data.SBV.SMT.SMTLibNames (sbvHiddenName, sbvName)
import Data.SBV.SMT.Utils   ( showTimeoutValue, alignPlain, debug
                            , mergeSExpr, SBVException(..), recordTranscript, TranscriptMsg(..)
                            )

import Data.SBV.Utils.ExtractIO
import Data.SBV.Utils.Lib       (qfsToString, unBar, mapToSortedList, showText, checkObservableName)
import Data.SBV.Utils.SExpr
import Data.SBV.Utils.PrettyNum (cvToSMTLibWith, solverRoundingMode)

import Data.SBV.Control.Types

import qualified Control.Exception as C

import GHC.Stack

-- | 'Data.SBV.Trans.Control.QueryT' as a 'SolverContext'.
instance MonadIO m => SolverContext (QueryT m) where
   constrain                   = addQueryConstraint False []                . quantifiedBool
   softConstrain               = addQueryConstraint True  []                . quantifiedBool
   namedConstraint nm          = addQueryConstraint False [(":named", nm)]  . quantifiedBool
   constrainWithAttribute attr = addQueryConstraint False attr              . quantifiedBool

   contextState = queryState

   registerKindInContext k = inNewContext (`registerKind` k)

   internalVariable :: forall a. Kind -> QueryT m (SBV a)
   internalVariable k = contextState >>= \st -> liftIO $ do
       sv  <- newInternalVariable st k
       pure $ SBV $ SVal k (Right (cache (const (pure sv))))

   setOption o
     | isStartModeOption o = error $ unlines [ ""
                                             , "*** Data.SBV: '" ++ show o ++ "' can only be set at start-up time."
                                             , "*** Hint: Move the call to 'setOption' before the query."
                                             ]
     | True                = do State{stCfg} <- contextState
                                send True $ setSMTOption stCfg o

-- | Adding a constraint, possibly with attributes and possibly soft. Only used internally.
-- Use 'constrain' and 'namedConstraint' from user programs.
addQueryConstraint :: (MonadIO m, MonadQuery m) => Bool -> [(String, String)] -> SBool -> m ()
addQueryConstraint isSoft atts b = do
  (cfg, sv) <- inNewContext $ \st -> do
    mapM_ (registerLabel "Constraint" st) [nm | (":named", nm) <- atts]
    v <- sbvToSV st b
    pure (stCfg st, v)
  unless (null atts && sv == trueSV) $
    send True $ smtAssert cfg isSoft atts (showText sv)

-- | Get the current configuration
getConfig :: (MonadIO m, MonadQuery m) => m SMTConfig
getConfig = queryConfig <$> getQueryState

-- | Goals declared by the program. Only 'queryObjectives' have been sent to the solver.
getObjectives :: (MonadIO m, MonadQuery m) => m [Objective (SV, SV)]
getObjectives = do State{rOptGoals} <- queryState
                   io $ reverse <$> readIORef rOptGoals

-- | Get the assertions put in via 'Data.SBV.sAssert'
getSBVAssertions :: (MonadIO m, MonadQuery m) => m [(String, Maybe CallStack, SV)]
getSBVAssertions = do State{rAsserts} <- queryState
                      io $ reverse <$> readIORef rAsserts

-- | Generalization of 'Data.SBV.Control.io'
io :: MonadIO m => IO a -> m a
io = liftIO

-- Check the sorts before sending the batch or starting any termination
-- proofs. Sequence operations on whole strings can carry a KChar tag
-- without registering a character sort.
checkSMTKinds :: SMTConfig -> ProgInfo -> Set.Set Kind -> ()
checkSMTKinds cfg info kinds
  | Left k <- progArrayChecks info
  = error $ unlines [ "*** Data.SBV: Unsupported array index in " ++ show k
                    , "*** Array indices cannot contain Rational values or sets of floating-point values."
                    ]
  | not (supportsChars (capabilities backend)), KChar `Set.member` kinds
  = error $ "*** Data.SBV: " ++ show (name backend) ++ " does not support symbolic characters in this configuration."
  | True = ()
  where backend = solver cfg

-- | Both submission and getValue must agree on exactly what this batch emits.
batchCommands :: SMTConfig -> State -> ProgInfo -> IncState -> IO ([IncCommand], [T.Text])
batchCommands cfg st progInfo is = do
        let arrange (i, (at, rt, es)) = ((i, at, rt), es)
        inps        <- reverse <$> readIORef (rNewInps is)
        ks          <- readIORef (rNewKinds is)
        allConsts   <- readIORef (rconstMap st)
        cnsts       <- mapToSortedList <$> readIORef (rNewConsts is)
        tbls        <- map arrange . mapToSortedList <$> readIORef (rNewTbls is)
        newUIs      <- readIORef (rNewUIs is)
        newDefns    <- readIORef (rNewDefns is)
        as          <- readIORef (rNewAsgns is)
        constraints <- readIORef (rNewConstraints is)

        let uis         = Map.toAscList (Map.withoutKeys newUIs (Map.keysSet newDefns))
            definitions = Map.toAscList newDefns

        pure ( toIncSMTLib cfg progInfo inps ks (allConsts, cnsts) tbls uis definitions as constraints cfg
             , mergeSExpr $ declAssertions progInfo (map getSV inps) uis
             )

-- | Send a checked batch to the solver.
syncUpSolver :: (MonadIO m, MonadQuery m) => SMTConfig -> State -> ProgInfo -> IncState -> m ()
syncUpSolver cfg st progInfo is = do
        (commands, assertions) <- io $ batchCommands cfg st progInfo is
        mapM_ (send True) $ mergeSExpr (concatMap (renderInc cfg) commands)

        QueryState{queryAssertionStackDepth = depth, queryDefinitionsSent} <- getQueryState

        -- Any new constraints that define a value? These are already sent as a part of the program above.
        let newDefinitions = ["(assert " <> showText sv <> ")" | sv <- drop queryDefinitionsSent (progDefinitions progInfo)]

        next <- io $ readIORef (rctr st)
        modifyQueryState $ \qs -> qs { queryDefinitionsSent = length (progDefinitions progInfo), queryNextNode = next }

        -- If we made any of these in an assertion frame, remember the assertions: What they are about (declarations,
        -- definitions) survives when that frame is popped, but the assertions do not. See 'Data.SBV.Control.pop'.
        let keep = assertions ++ newDefinitions
        unless (depth == 0 || null keep) $
           modifyQueryState $ \qs -> qs { queryDeclAssertions = (depth, keep) : queryDeclAssertions qs }

-- | Run deferred termination and productivity checks before sending newly encountered definitions.
verifyMeasureChecks :: SMTConfig -> State -> [(String, Bool, SMTConfig -> IO ())] -> IO ()
verifyMeasureChecks cfg st checks = do
        -- If this session is part of a termination argument, make sure it isn't circular
        checkMeasureContext cfg st

        skip <- readIORef (rSkipMeasureChecks st)

        -- Productive functions describe values that might be infinite, which we can only approximate: No finite
        -- value satisfies the definition of an infinite one, so anything can be proven about them. TP keeps track of
        -- this, and qualifies the proofs that depend on such functions. We have no means of doing so here. So, unless
        -- we're running on behalf of TP (which skips the checks here and does its own), we reject them.
        unless skip $ do
          productive <- (\m -> [nm | (nm, UncheckedProductive{}) <- Map.toList m]) <$> readIORef (rNoTermCheckFunctions st)
          unless (null productive) $
            error $ unlines $ [ ""
                              , "*** Data.SBV: Productive functions can only be used in TP proofs."
                              , "***"
                              ]
                           ++ [ "***   Function: " ++ nm | nm <- productive]
                           ++ [ "***"
                              , "*** A productive function (smtProductiveFunction, or an enumeration that might"
                              , "*** be infinite, such as [n ..]) stands for a value that can be infinite. SBV can"
                              , "*** only approximate such values, and results that depend on them need not hold."
                              , "*** TP keeps track of this dependency, see Data.SBV.TP. Otherwise:"
                              , "***"
                              , "***   - If the function always terminates, use smtFunction instead."
                              , "***   - For enumerations, give an upper bound and a constant step."
                              ]

        unless (skip || null checks) $ do
          let nms = map (\(n, _, _) -> n) checks
          debug cfg ["[MEASURE] Verifying termination measures for: " <> T.pack (intercalate ", " nms)]
          mapM_ (\(nm, isProductive, check) -> do
                    debug cfg ["[MEASURE] Checking: " <> T.pack nm]
                    -- Counterexamples to rejected measure candidates are internal; no need to validate them
                    check cfg{validateModel = False}
                    let tag = if isProductive then "productive" else "terminating"
                    debug cfg ["[MEASURE] Passed (" <> tag <> "): " <> T.pack nm]
                ) checks

-- | Retrieve the query context
getQueryState :: (MonadIO m, MonadQuery m) => m QueryState
getQueryState = do state <- queryState
                   mbQS  <- io $ readIORef (rQueryState state)
                   case mbQS of
                     Nothing -> error $ unlines [ ""
                                                , "*** Data.SBV: Impossible happened: Query context required in a non-query mode."
                                                , "Please report this as a bug!"
                                                ]
                     Just qs -> pure qs

-- | Generalization of 'Data.SBV.Control.modifyQueryState'
modifyQueryState :: (MonadIO m, MonadQuery m) => (QueryState -> QueryState) -> m ()
modifyQueryState f = do state <- queryState
                        mbQS  <- io $ readIORef (rQueryState state)
                        case mbQS of
                          Nothing -> error $ unlines [ ""
                                                     , "*** Data.SBV: Impossible happened: Query context required in a non-query mode."
                                                     , "Please report this as a bug!"
                                                     ]
                          Just qs -> let fqs = f qs
                                     in fqs `seq` io $ writeIORef (rQueryState state) $ Just fqs

-- | Generalization of 'Data.SBV.Control.getAssertionStackDepth'
getAssertionStackDepth :: (MonadIO m, MonadQuery m) => m Int
getAssertionStackDepth = queryAssertionStackDepth <$> getQueryState

-- | Upon a pop, we need to restore all arrays and tables. See: http://github.com/LeventErkok/sbv/issues/374
restoreTablesAndArrays :: (MonadIO m, MonadQuery m) => m ()
restoreTablesAndArrays = do st <- queryState

                            tCount <- Map.size  <$> (io . readIORef) (rtblMap   st)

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
                                     restoreDefinitionAssertions
                                     modifyQueryState $ \s -> s{queryAssertionStackDepth = depth - i}
                                     restoreDeclAssertions (depth - i)
   where shl 1 = "one level"
         shl n = show n ++ " levels"

-- Solvers without define-fun declare a fresh constant and assert its
-- defining equality. The declaration survives a pop or reset, the equality
-- does not. Only custom solvers currently need this fallback.
restoreDefinitionAssertions :: (MonadIO m, MonadQuery m) => m ()
restoreDefinitionAssertions = do
  cfg <- getConfig
  unless (supportsDefineFun (capabilities (solver cfg))) $ do
    st <- queryState
    assertions <- io $ do
      info   <- readIORef (rProgInfo st)
      consts <- readIORef (rconstMap st)
      tbls   <- readIORef (rtblMap st)
      pgm    <- readIORef (spgm st)
      let tables = [((i, at, rt), es) | ((at, rt, es), i) <- Map.toList tbls]
      pure $ definitionAssertions cfg info (mapToSortedList consts) tables pgm
    mapM_ (send True) assertions

-- Every top-level node must belong to the initial program or a submitted
-- batch. Check before a read and before advancing the counter in a later
-- batch, so an unsent cache entry can never become a valid solver name.
checkSubmitted :: State -> Int -> IO ()
checkSubmitted st next = do
  allocated <- readIORef (rctr st)
  when (allocated /= next) $
    error "Data.SBV: The symbolic state contains nodes that have not been sent to the solver."

-- | Generalization of 'Data.SBV.Control.inNewContext'
inNewContext :: (MonadIO m, MonadQuery m) => (State -> IO a) -> m a
inNewContext act = do
  st  <- queryState
  QueryState{queryConfig = cfg, queryNextNode} <- getQueryState
  io $ checkSubmitted st queryNextNode
  (batch, (info, r)) <- io $ withNewIncState Submit st $ \s -> do
    previous <- progValidity <$> readIORef (rProgInfo s)
    result   <- act s
    progInfo <- readIORef (rProgInfo s)

    -- Check the batch while we can still roll it back. In particular, a
    -- failed termination check must be repeated if the caller retries.
    -- Built-in sorts like KChar need no declaration, so check all used kinds.
    kinds <- readIORef (rUsedKinds s)
    let !_ = checkSMTKinds cfg progInfo kinds
    checks <- readIORef (rIncState s) >>= readIORef . rNewMeasureChecks
    verifyMeasureChecks cfg s checks

    -- Predicate definitions survive pop and resetAssertions, like the sorts.
    let new = progValidity progInfo `Map.difference` previous
    pure (progInfo{progValidity = new}, result)

  syncUpSolver cfg st info batch
  pure r

-- | Generalization of 'Data.SBV.sObserve'. A query must send any new
-- definitions to the solver before subsequent uses of the observed term.
sObserve :: MonadSymbolic m => String -> SVal -> m ()
sObserve nm x
  | Just bad <- checkObservableName nm = error bad
  | True = do st <- symbolicEnv
              liftIO $ do qs <- readIORef (rQueryState st)
                          case qs of
                            Nothing -> observe st
                            Just{}  -> runReaderT (runQueryT (inNewContext observe)) st
  where observe st = do sv <- svToSV st x
                        recordObservable st (T.pack nm) (const True) sv

-- | Generalization of 'Data.SBV.Control.freshVar_'
freshVar_ :: forall a m. (MonadIO m, MonadQuery m, SymVal a) => m (SBV a)
freshVar_ = inNewContext $ \st -> do
              v <- SBV <$> svMkSymVar QueryVar k Nothing st
              mkSymValInit st v
              pure v
  where k = kindOf (Proxy @a)

-- | Generalization of 'Data.SBV.Control.freshVar'
freshVar :: forall a m. (MonadIO m, MonadQuery m, SymVal a) => String -> m (SBV a)
freshVar nm = inNewContext $ \st -> do
                v <- SBV <$> svMkSymVar QueryVar k (Just nm) st
                mkSymValInit st v
                pure v
  where k = kindOf (Proxy @a)

-- | Generalization of 'Data.SBV.Control.queryDebug'
queryDebug :: (MonadIO m, MonadQuery m) => [T.Text] -> m ()
queryDebug msgs = do QueryState{queryConfig} <- getQueryState
                     io $ do debug queryConfig msgs
                             recordTranscript (transcript queryConfig) (DebugMsg (T.unlines msgs))

-- | A check or abduct request supersedes the old result before we have
-- parsed the reply. Changing the assertion stack invalidates either result.
trackAsserts :: (MonadIO m, MonadQuery m) => T.Text -> m ()
trackAsserts s
   | starts "(get-value"                     = pure ()
   | starts "(check-sat"                     = update $ const AwaitingCheck
   | starts "(get-abduct"                    = update $ const AwaitingAbduct
   | starts "(declare-" || starts "(define-" = update $ invalidate NewDeclarations
   | any starts ["(assert", "(push", "(pop", "(reset-assertions"]
   = update $ invalidate NeedsCheck
   | True                                    = pure ()
  where starts   = (`T.isPrefixOf` T.dropWhile isSpace s)
        update f = do State{rModelState} <- queryState
                      liftIO $ modifyIORef' rModelState f

        invalidate reason Checked{}       = reason
        invalidate reason NewDeclarations = reason
        invalidate _      AfterOptimize   = AfterOptimize
        invalidate _      NeedsCheck      = NeedsCheck
        invalidate _      AwaitingCheck   = NeedsCheck
        invalidate _      AwaitingAbduct  = NeedsCheck
        invalidate _      HasAbduct       = NeedsCheck

-- | Both ordinary checks and checks with assumptions replace the last result.
recordCheckSatResult :: (MonadIO m, MonadQuery m) => CheckSatResult -> m ()
recordCheckSatResult result = do
  State{rModelState} <- queryState
  liftIO $ writeIORef rModelState (Checked result)

-- | Only a Boolean definition permits another get-abduct-next. In
-- particular, "fail" ends the search even after an earlier success.
abductState :: SExpr -> ModelState
abductState (EApp [ECon "define-fun", _, EApp [], ECon "Bool", _]) = HasAbduct
abductState _                                                      = NeedsCheck

-- | The raw interfaces in Data.SBV.Internals can send a request and read its
-- answer separately. Only trust a single reply to an outstanding request.
-- For example, an unrelated echo can also return the string "unsat".
recordRawResult :: (MonadIO m, MonadQuery m) => [String] -> m ()
recordRawResult replies = do
  State{rModelState} <- queryState
  liftIO $ modifyIORef' rModelState $ \case
    AwaitingCheck  -> case map words replies of
                        [["sat"]]       -> Checked Sat
                        [["unsat"]]     -> Checked Unsat
                        [["unknown"]]   -> Checked Unk
                        [["delta-sat"]] -> Checked (DSat Nothing)
                        _               -> NeedsCheck
    AwaitingAbduct -> case replies of
                        [reply] | Right e <- parseSExpr reply -> abductState e
                        _                                      -> NeedsCheck
    other          -> other

-- | Generalization of 'Data.SBV.Control.ask'
ask :: (MonadIO m, MonadQuery m) => T.Text -> m String
ask s = askIgnoring s []

-- | Send a string to the solver, and return the response. Except, if the response
-- is one of the "ignore" ones, keep querying.
askIgnoring :: (MonadIO m, MonadQuery m) => T.Text -> [String] -> m String
askIgnoring s ignoreList = do

           trackAsserts s

           QueryState{queryAsk, queryRetrieveResponse, queryTimeOutValue} <- getQueryState

           case queryTimeOutValue of
             Nothing -> queryDebug ["[SEND] " `alignPlain` s]
             Just i  -> queryDebug ["[SEND, TimeOut: " <> showTimeoutValue i <> "] " `alignPlain` s]
           r <- io $ queryAsk queryTimeOutValue s
           queryDebug ["[RECV] " `alignPlain` T.pack r]

           let loop currentResponse
                 | currentResponse `notElem` ignoreList
                 = pure currentResponse
                 | True
                 = do queryDebug ["[WARN] Previous response is explicitly ignored, beware!"]
                      newResponse <- io $ queryRetrieveResponse queryTimeOutValue
                      queryDebug ["[RECV] " `alignPlain` T.pack newResponse]
                      loop newResponse

           loop r

-- | Generalization of 'Data.SBV.Control.send'
send :: (MonadIO m, MonadQuery m) => Bool -> T.Text -> m ()
send requireSuccess s = do

            trackAsserts s

            QueryState{queryAsk, querySend, queryConfig, queryTimeOutValue} <- getQueryState

            if requireSuccess && supportsCustomQueries (capabilities (solver queryConfig))
               then do r <- io $ queryAsk queryTimeOutValue s

                       case words r of
                         ["success"] -> queryDebug ["[GOOD] " `alignPlain` s]
                         _           -> do case queryTimeOutValue of
                                             Nothing -> queryDebug ["[FAIL] " `alignPlain` s]
                                             Just i  -> queryDebug ["[FAIL, TimeOut: " <> showTimeoutValue i <> "]  " `alignPlain` s]


                                           let cmd = case T.words (T.dropWhile (\c -> isSpace c || isPunctuation c) s) of
                                                       (c:_) -> T.unpack c
                                                       _     -> "Command"

                                           unexpected cmd s "success" Nothing r Nothing

               else do -- fire and forget. if you use this, you're on your own!
                       queryDebug ["[FIRE] " `alignPlain` s]
                       io $ querySend queryTimeOutValue s

-- | Generalization of 'Data.SBV.Control.retrieveResponse'
retrieveResponse :: (MonadIO m, MonadQuery m) => String -> Maybe Int -> m [String]
retrieveResponse userTag mbTo = do
             ts  <- io (show <$> getZonedTime)

             let synchTag = show $ userTag ++ " (at: " ++ ts ++ ")"
                 cmd = "(echo " ++ synchTag ++ ")"

             queryDebug ["[SYNC] Attempting to synchronize with tag: " <> T.pack synchTag]

             send False (T.pack cmd)

             QueryState{queryRetrieveResponse} <- getQueryState

             let loop sofar = do
                  s <- io $ queryRetrieveResponse mbTo

                  -- strictly speaking SMTLib requires solvers to print quotes around
                  -- echo'ed strings, but they don't always do. Accommodate for that
                  -- here, though I wish we didn't have to.
                  if s == synchTag || show s == synchTag
                     then do queryDebug ["[SYNC] Synchronization achieved using tag: " <> T.pack synchTag]
                             pure $ reverse sofar
                     else do queryDebug ["[RECV] " `alignPlain` T.pack s]
                             loop (s : sofar)

             loop []

-- | Check the solver state at the public model readers. Rechecking
-- implicitly could switch models between reads or drop assumptions.
requireModel :: (MonadIO m, MonadQuery m) => String -> m ()
requireModel caller = do
  State{rModelState} <- queryState
  liftIO (readIORef rModelState) >>= \case
    Checked Sat    -> pure ()
    Checked DSat{} -> pure ()
    Checked Unk    -> pure () -- Some solvers provide a candidate model.
    Checked Unsat  -> error $ prefix ++ "No model is available after Unsat."
    AwaitingCheck  -> error $ prefix ++ "Read the pending satisfiability check's response first."
    AfterOptimize  -> error $ prefix ++ "Call checkSat after getOptimizeResult or inspect the returned models directly."
    AwaitingAbduct -> error $ prefix ++ "Read the pending abduct response first."
    HasAbduct      -> error $ prefix ++ "Call checkSat after getAbduct before reading a model."
    NewDeclarations -> error $ unlines
      [ prefix ++ "A declaration or definition was sent since the last satisfiability check."
      , "Call checkSat again or repeat checkSatAssuming with the same assumptions."
      ]
    NeedsCheck     -> error $ unlines
      [ prefix ++ "Check satisfiability after changing the assertion stack."
      , "Call checkSat or checkSatAssuming and read all values from the same model."
      ]
  where prefix = "Data.SBV." ++ caller ++ ": "

-- | Generalization of 'Data.SBV.Control.getValue'
getValue :: (MonadIO m, MonadQuery m, SymVal a) => SBV a -> m a
getValue s = do
      requireModel "getValue"

      -- An optimized model may contain extended values.
      QueryState{queryObjectives = objs, queryConfig, queryNextNode} <- getQueryState
      unless (null objs) $ do
         ovs <- getObjectiveValues
         case [() | (_, ExtendedCV _) <- ovs] of
           [] -> pure ()    -- We're good, all objectives are within the domain
           _  -> do cfg <- getConfig
                    m   <- getModel
                    ov  <- getObjectiveValues

                    let mdl = LexicographicResult (SatExtField cfg m{modelObjectives = ov})

                        align "" = "***"
                        align l  = "*** " ++ l

                    error $ unlines $ "" : map align ([
                                "Data.SBV.getValue: The current solver state is satisfiable in an extension field."
                              , "That is, the optimized values assume epsilon/infinity values."
                              , ""
                              , "Use 'getOptimizeResult Lexicographic' in a query or 'optimize' directly"
                              , "and inspect the objective values explicitly."
                              , ""
                              , "The current model is:"
                              , ""
                              ] ++ map ("    " ++) (lines (show mdl)))

      st <- queryState
      io $ checkSubmitted st queryNextNode
      io (lookupCachedSV st (unSBV s)) >>= \case
        Just sv -> fromCV <$> getValueCV Nothing sv
        Nothing -> do
          queryDebug ["[getValue] Translating a temporary expression"]
          term <- io $ localValue queryConfig st s
          case term of
            Left sv   -> fromCV <$> getValueCV Nothing sv
            Right rhs -> fromCV <$> getLocalValue (kindOf s) rhs

-- A cache miss can still hash-cons to a known node. Otherwise bind each
-- new node once, in dependency order. The only thing to escape the scope
-- of the snapshot is an existing node or the fully rendered term.
localValue :: SMTConfig -> State -> SBV a -> IO (Either SV T.Text)
localValue cfg st s = snd <$> withNewIncState Temporary st translate
  where translate ctx = do
          previous <- progValidity <$> readIORef (rProgInfo ctx)
          observed <- S.length <$> readIORef (rObservables ctx)
          sv       <- sbvToSV ctx s
          info     <- readIORef (rProgInfo ctx)
          kinds    <- readIORef (rUsedKinds ctx)
          let !_ = checkSMTKinds cfg info kinds
              new = progValidity info `Map.difference` previous
          batch <- readIORef (rIncState ctx)
          (commands, _) <- batchCommands cfg ctx info{progValidity = new} batch

          -- Observations have no SMT command of their own, but rolling
          -- one back silently would lose its entry in getObservables.
          count <- S.length <$> readIORef (rObservables ctx)
          when (count /= observed) $ rejected "a new observable" advice
          case commands of
            [] -> pure (Left sv)
            _  -> do bs <- mapM binding commands
                     let !term = T.concat (bs ++ [showText sv, T.replicate (length bs) ")"])
                     pure (Right term)

        binding (Binding (v, rhs) _) = pure $ "(let ((" <> showText v <> " " <> rhs <> ")) "
        binding (DeclareTypes ks _)  = rejected ("declaring " ++ types ks)
                                                "Use registerType for the required type, then call checkSat again."
        binding (Command why _)      = rejected why advice

        types [] = "a new type predicate"
        types ks = intercalate ", " (map (T.unpack . showBaseKind) ks)

        advice = "Constrain a fresh variable to equal the expression, call checkSat again,\nthen read the variable."
        rejected why hint = error $ unlines
          [ "Data.SBV.getValue: This expression requires " ++ why ++ "."
          , "The current model is unchanged."
          , hint
          , "If you used checkSatAssuming, repeat it with the same assumptions instead."
          ]

-- | A class which allows for sexpr-conversion to functions
class (HasKind r, SatModel r) => SMTFunction fun a r | fun -> a r where
  sexprToArg     :: (MonadIO m, SolverContext m) => fun -> [SExpr] -> m (Maybe a)
  smtFunName     :: (MonadIO m, SolverContext m) => fun -> m ((String, Maybe [String]), Bool)
  smtFunSaturate :: fun -> SBV r
  smtFunType     :: fun -> SBVType
  smtFunDefault  :: fun -> Maybe r
  sexprToFun     :: (MonadIO m, SolverContext m, MonadQuery m, MonadSymbolic m, SymVal r) => fun -> String -> (String, SExpr) -> m (Either String ([(a, r)], r))

  {-# MINIMAL sexprToArg, smtFunSaturate, smtFunType  #-}

  -- Given the function, figure out a default "return value"
  smtFunDefault _
    | let v = defaultKindedValue (kindOf (Proxy @r)), Just (res, []) <- parseCVs [v]
    = Just res
    | True
    = Nothing

  -- Discover the name in an isolated state. Inspecting a model must not add
  -- declarations to the live solver, which can invalidate its current model.
  smtFunName f = do State{rUIMap, stCfg} <- contextState
                    uiMap <- liftIO $ readIORef rUIMap
                    probe <- mkNewState stCfg{verbose = False} (LambdaGen (Just 0))
                    nm    <- findName probe uiMap
                    case nm `Map.lookup` uiMap of
                      Nothing -> error $ unlines
                        [ ""
                        , "*** Data.SBV.getFunction: Uninterpreted function " ++ show nm ++ " is not registered in this context."
                        , "*** Use it in a constraint, or call registerFunction before entering the query."
                        , "*** Then check satisfiability before calling getFunction."
                        , "*** getFunction only inspects the current model; it does not register functions or rerun checkSat."
                        ]
                      -- SMT signatures do not distinguish curried and uncurried
                      -- Haskell functions. Keep the registered display convention.
                      Just (isCurried, mbArgs, ty)
                        | ty == smtFunType f -> pure ((nm, mbArgs), isCurried)
                        | True -> error $ unlines
                            [ ""
                            , "*** Data.SBV.getFunction: Uninterpreted function " ++ show nm ++ " used at incompatible SMT signatures."
                            , "***    Requested argument/result sorts: " ++ show (smtFunType f)
                            , "***    Declared argument/result sorts:  " ++ show ty
                            ]
    where cantFind uiMap = error $ unlines $    [ ""
                                                , "*** Data.SBV.getFunction: Must be called on an uninterpreted function!"
                                                , "***"
                                                , "***    Expected to receive a function created by \"uninterpret\""
                                                ]
                                             ++ tag
                                             ++ [ "***"
                                                , "*** Make sure to call getFunction on uninterpreted functions only!"
                                                , "*** If that is already the case, please report this as a bug."
                                                ]
             where tag = case map fst (Map.toList uiMap) of
                               []    -> [ "***    But, there are no matching uninterpreted functions in the context." ]
                               [x]   -> [ "***    The only possible candidate is: " ++ x ]
                               cands -> [ "***    Candidates are:"
                                        , "***        " ++ intercalate ", " cands
                                        ]

          findName st@State{spgm} uiMap = do
             r <- liftIO $ sbvToSV st (smtFunSaturate f)
             liftIO $ forceSVArg r
             SBVPgm asgns <- liftIO $ readIORef spgm


             case S.findIndexR ((== r) . fst) asgns of
               Nothing -> cantFind uiMap
               Just i  -> case asgns `S.index` i of
                            (sv, SBVApp (Uninterpreted nm) _) | r == sv -> pure (T.unpack nm)
                            _                                           -> cantFind uiMap

  sexprToFun f nm (s, e) = do
    si    <- contextState >>= getSInfo
    mbRes <- case parseSExprFunction e of
               Just (Left nm') -> case (unBar nm == unBar nm', smtFunDefault f) of
                                    (True, Just v) -> pure $ Just ([], v)
                                    _              -> bailOut
               Just (Right v)  -> convert si v
               Nothing         -> do mbPVS <- pointWiseExtract nm (smtFunType f)
                                     case mbPVS of
                                       Nothing  -> pure Nothing
                                       Just pts -> convert si pts
    pure $ maybe (Left s) Right mbRes
    where convert st (vs, d) = do ps <- mapM (sexprPoint st) vs
                                  pure $ (,) <$> sequenceA ps <*> sexprToVal st d

          sexprPoint st (as, v) = do mbA <- sexprToArg f as
                                     pure $ (,) <$> mbA <*> sexprToVal st v

          bailOut = error $ unlines [ ""
                                       , "*** Data.SBV.getFunction: Unable to extract an interpretation for function " ++ show nm
                                       , "***"
                                       , "*** Failed while trying to extract a pointwise interpretation."
                                       , "***"
                                       , "*** This could be a bug with SBV or the backend solver. Please report!"
                                       ]

-- | Pointwise function value extraction. If we get unlucky and can't parse z3's output (happens
-- when we have all booleans and z3 decides to spit out an expression), just brute force our
-- way out of it. Note that we only do this if we have a pure boolean type, as otherwise we'd blow
-- up. And I think it'll only be necessary then, I haven't seen z3 try anything smarter in other scenarios.
pointWiseExtract ::  forall m. (MonadIO m, MonadQuery m) => String -> SBVType -> m (Maybe ([([SExpr], SExpr)], SExpr))
pointWiseExtract nm typ = tryPointWise
  where trueSExpr  = ENum (1, Nothing, True)
        falseSExpr = ENum (0, Nothing, True)

        isTrueSExpr (ENum (1, Nothing, True)) = True
        isTrueSExpr (ENum (0, Nothing, True)) = False
        isTrueSExpr s                         = error $ "Data.SBV.pointWiseExtract: Impossible happened: Received: " ++ show s

        (nArgs, isBoolFunc) = case typ of
                                SBVType ts -> (length ts - 1, all (== KBool) ts)

        getBVal :: [SExpr] -> m ([SExpr], SExpr)
        getBVal args = do let shc c | isTrueSExpr c = "true"
                                    | True          = "false"

                              as = unwords $ map shc args

                              cmd   = "(get-value ((" <> T.pack nm <> " " <> T.pack as <> ")))"

                              bad   = unexpected "get-value" cmd ("pointwise value of boolean function " ++ nm ++ " on " ++ show as) Nothing

                          r <- ask cmd

                          parse r bad $ \case EApp [EApp [_, e]] -> pure (args, e)
                                              _                  -> bad r Nothing

        getBVals :: m [([SExpr], SExpr)]
        getBVals = mapM getBVal $ replicateM nArgs [falseSExpr, trueSExpr]

        tryPointWise
          | not isBoolFunc
          = pure Nothing
          | nArgs < 1
          = error $ "Data.SBV.pointWiseExtract: Impossible happened, nArgs < 1: " ++ show nArgs ++ " type: " ++ show typ
          | True
          = do vs <- getBVals
               -- Pick the value that will give us the fewer entries
               let (trues, falses) = partition (\(_, v) -> isTrueSExpr v) vs
               pure $ Just $ if length trues <= length falses
                               then (trues,  falseSExpr)
                               else (falses, trueSExpr)

-- | Use symbolic arguments for discovery: uninterpreted sorts need not have
-- a concrete default value. These variables belong only to the probe state.
-- The forall is safe since smtFunSaturate supplies the argument's actual kind.
mkSaturatingArg :: forall a. Kind -> SBV a
mkSaturatingArg k = SBV $ SVal k $ Right $ cache $ \st -> newInternalVariable st k

-- | Functions of arity 1
instance ( SymVal a, HasKind a
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV r) a r
         where
  sexprToArg _ [a0] = contextState >>= getSInfo >>= \si -> pure $ sexprToVal si a0
  sexprToArg _ _    = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @r)]

  smtFunSaturate f = f $ mkSaturatingArg (kindOf (Proxy @a))

-- | Functions of arity 2
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV b -> SBV r) (a, b) r
         where
  sexprToArg _ [a0, a1] = contextState >>= getSInfo >>= \si -> pure $ (,) <$> sexprToVal si a0 <*> sexprToVal si a1
  sexprToArg _ _        = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @r)]

  smtFunSaturate f = f (mkSaturatingArg (kindOf (Proxy @a)))
                       (mkSaturatingArg (kindOf (Proxy @b)))

-- | Functions of arity 3
instance ( SymVal a,   HasKind a
         , SymVal b,   HasKind b
         , SymVal c,   HasKind c
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV b -> SBV c -> SBV r) (a, b, c) r
         where
  sexprToArg _ [a0, a1, a2] = contextState >>= getSInfo >>= \si -> pure $ (,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2
  sexprToArg _ _            = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @r)]

  smtFunSaturate f = f (mkSaturatingArg (kindOf (Proxy @a)))
                       (mkSaturatingArg (kindOf (Proxy @b)))
                       (mkSaturatingArg (kindOf (Proxy @c)))

-- | Functions of arity 4
instance ( SymVal a,   HasKind a
         , SymVal b,   HasKind b
         , SymVal c,   HasKind c
         , SymVal d,   HasKind d
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV b -> SBV c -> SBV d -> SBV r) (a, b, c, d) r
         where
  sexprToArg _ [a0, a1, a2, a3] = contextState >>= getSInfo >>= \si -> pure $ (,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3
  sexprToArg _ _                = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @r)]

  smtFunSaturate f = f (mkSaturatingArg (kindOf (Proxy @a)))
                       (mkSaturatingArg (kindOf (Proxy @b)))
                       (mkSaturatingArg (kindOf (Proxy @c)))
                       (mkSaturatingArg (kindOf (Proxy @d)))

-- | Functions of arity 5
instance ( SymVal a,   HasKind a
         , SymVal b,   HasKind b
         , SymVal c,   HasKind c
         , SymVal d,   HasKind d
         , SymVal e,   HasKind e
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV b -> SBV c -> SBV d -> SBV e -> SBV r) (a, b, c, d, e) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4] = contextState >>= getSInfo >>= \si -> pure $ (,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4
  sexprToArg _ _                    = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @r)]

  smtFunSaturate f = f (mkSaturatingArg (kindOf (Proxy @a)))
                       (mkSaturatingArg (kindOf (Proxy @b)))
                       (mkSaturatingArg (kindOf (Proxy @c)))
                       (mkSaturatingArg (kindOf (Proxy @d)))
                       (mkSaturatingArg (kindOf (Proxy @e)))

-- | Functions of arity 6
instance ( SymVal a,   HasKind a
         , SymVal b,   HasKind b
         , SymVal c,   HasKind c
         , SymVal d,   HasKind d
         , SymVal e,   HasKind e
         , SymVal f,   HasKind f
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV b -> SBV c -> SBV d -> SBV e -> SBV f -> SBV r) (a, b, c, d, e, f) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4, a5] = contextState >>= getSInfo >>= \si -> pure $ (,,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4 <*> sexprToVal si a5
  sexprToArg _ _                        = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @r)]

  smtFunSaturate f = f (mkSaturatingArg (kindOf (Proxy @a)))
                       (mkSaturatingArg (kindOf (Proxy @b)))
                       (mkSaturatingArg (kindOf (Proxy @c)))
                       (mkSaturatingArg (kindOf (Proxy @d)))
                       (mkSaturatingArg (kindOf (Proxy @e)))
                       (mkSaturatingArg (kindOf (Proxy @f)))

-- | Functions of arity 7
instance ( SymVal a,   HasKind a
         , SymVal b,   HasKind b
         , SymVal c,   HasKind c
         , SymVal d,   HasKind d
         , SymVal e,   HasKind e
         , SymVal f,   HasKind f
         , SymVal g,   HasKind g
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV b -> SBV c -> SBV d -> SBV e -> SBV f -> SBV g -> SBV r) (a, b, c, d, e, f, g) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4, a5, a6] = contextState >>= getSInfo >>= \si -> pure $ (,,,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4 <*> sexprToVal si a5 <*> sexprToVal si a6
  sexprToArg _ _                            = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @g), kindOf (Proxy @r)]

  smtFunSaturate f = f (mkSaturatingArg (kindOf (Proxy @a)))
                       (mkSaturatingArg (kindOf (Proxy @b)))
                       (mkSaturatingArg (kindOf (Proxy @c)))
                       (mkSaturatingArg (kindOf (Proxy @d)))
                       (mkSaturatingArg (kindOf (Proxy @e)))
                       (mkSaturatingArg (kindOf (Proxy @f)))
                       (mkSaturatingArg (kindOf (Proxy @g)))

-- | Functions of arity 8
instance ( SymVal a,   HasKind a
         , SymVal b,   HasKind b
         , SymVal c,   HasKind c
         , SymVal d,   HasKind d
         , SymVal e,   HasKind e
         , SymVal f,   HasKind f
         , SymVal g,   HasKind g
         , SymVal h,   HasKind h
         , SatModel r, HasKind r
         ) => SMTFunction (SBV a -> SBV b -> SBV c -> SBV d -> SBV e -> SBV f -> SBV g -> SBV h -> SBV r) (a, b, c, d, e, f, g, h) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4, a5, a6, a7] = contextState >>= getSInfo >>= \si -> pure $ (,,,,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4 <*> sexprToVal si a5 <*> sexprToVal si a6 <*> sexprToVal si a7
  sexprToArg _ _                                = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @g), kindOf (Proxy @h), kindOf (Proxy @r)]

  smtFunSaturate f = f (mkSaturatingArg (kindOf (Proxy @a)))
                       (mkSaturatingArg (kindOf (Proxy @b)))
                       (mkSaturatingArg (kindOf (Proxy @c)))
                       (mkSaturatingArg (kindOf (Proxy @d)))
                       (mkSaturatingArg (kindOf (Proxy @e)))
                       (mkSaturatingArg (kindOf (Proxy @f)))
                       (mkSaturatingArg (kindOf (Proxy @g)))
                       (mkSaturatingArg (kindOf (Proxy @h)))

-- | Curried functions of arity 2
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SatModel r, HasKind r
         ) => SMTFunction ((SBV a, SBV b) -> SBV r) (a, b) r
         where
  sexprToArg _ [a0, a1] = contextState >>= getSInfo >>= \si -> pure $ (,) <$> sexprToVal si a0 <*> sexprToVal si a1
  sexprToArg _ _        = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @r)]

  smtFunSaturate f = f ( mkSaturatingArg (kindOf (Proxy @a))
                       , mkSaturatingArg (kindOf (Proxy @b))
                       )

-- | Curried functions of arity 3
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SymVal c,  HasKind c
         , SatModel r, HasKind r
         ) => SMTFunction ((SBV a, SBV b, SBV c) -> SBV r) (a, b, c) r
         where
  sexprToArg _ [a0, a1, a2] = contextState >>= getSInfo >>= \si -> pure $ (,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2
  sexprToArg _ _            = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @r)]

  smtFunSaturate f = f ( mkSaturatingArg (kindOf (Proxy @a))
                       , mkSaturatingArg (kindOf (Proxy @b))
                       , mkSaturatingArg (kindOf (Proxy @c))
                       )

-- | Curried functions of arity 4
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SymVal c,  HasKind c
         , SymVal d,  HasKind d
         , SatModel r, HasKind r
         ) => SMTFunction ((SBV a, SBV b, SBV c, SBV d) -> SBV r) (a, b, c, d) r
         where
  sexprToArg _ [a0, a1, a2, a3] = contextState >>= getSInfo >>= \si -> pure $ (,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3
  sexprToArg _ _                = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @r)]

  smtFunSaturate f = f ( mkSaturatingArg (kindOf (Proxy @a))
                       , mkSaturatingArg (kindOf (Proxy @b))
                       , mkSaturatingArg (kindOf (Proxy @c))
                       , mkSaturatingArg (kindOf (Proxy @d))
                       )

-- | Curried functions of arity 5
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SymVal c,  HasKind c
         , SymVal d,  HasKind d
         , SymVal e,  HasKind e
         , SatModel r, HasKind r
         ) => SMTFunction ((SBV a, SBV b, SBV c, SBV d, SBV e) -> SBV r) (a, b, c, d, e) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4] = contextState >>= getSInfo >>= \si -> pure $ (,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4
  sexprToArg _ _                    = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @r)]

  smtFunSaturate f = f ( mkSaturatingArg (kindOf (Proxy @a))
                       , mkSaturatingArg (kindOf (Proxy @b))
                       , mkSaturatingArg (kindOf (Proxy @c))
                       , mkSaturatingArg (kindOf (Proxy @d))
                       , mkSaturatingArg (kindOf (Proxy @e))
                       )

-- | Curried functions of arity 6
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SymVal c,  HasKind c
         , SymVal d,  HasKind d
         , SymVal e,  HasKind e
         , SymVal f,  HasKind f
         , SatModel r, HasKind r
         ) => SMTFunction ((SBV a, SBV b, SBV c, SBV d, SBV e, SBV f) -> SBV r) (a, b, c, d, e, f) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4, a5] = contextState >>= getSInfo >>= \si -> pure $ (,,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4 <*> sexprToVal si a5
  sexprToArg _ _                        = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @r)]

  smtFunSaturate f = f ( mkSaturatingArg (kindOf (Proxy @a))
                       , mkSaturatingArg (kindOf (Proxy @b))
                       , mkSaturatingArg (kindOf (Proxy @c))
                       , mkSaturatingArg (kindOf (Proxy @d))
                       , mkSaturatingArg (kindOf (Proxy @e))
                       , mkSaturatingArg (kindOf (Proxy @f))
                       )

-- | Curried functions of arity 7
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SymVal c,  HasKind c
         , SymVal d,  HasKind d
         , SymVal e,  HasKind e
         , SymVal f,  HasKind f
         , SymVal g,  HasKind g
         , SatModel r, HasKind r
         ) => SMTFunction ((SBV a, SBV b, SBV c, SBV d, SBV e, SBV f, SBV g) -> SBV r) (a, b, c, d, e, f, g) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4, a5, a6] = contextState >>= getSInfo >>= \si -> pure $ (,,,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4 <*> sexprToVal si a5 <*> sexprToVal si a6
  sexprToArg _ _                            = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @g), kindOf (Proxy @r)]

  smtFunSaturate f = f ( mkSaturatingArg (kindOf (Proxy @a))
                       , mkSaturatingArg (kindOf (Proxy @b))
                       , mkSaturatingArg (kindOf (Proxy @c))
                       , mkSaturatingArg (kindOf (Proxy @d))
                       , mkSaturatingArg (kindOf (Proxy @e))
                       , mkSaturatingArg (kindOf (Proxy @f))
                       , mkSaturatingArg (kindOf (Proxy @g))
                       )

-- | Curried functions of arity 8
instance ( SymVal a,  HasKind a
         , SymVal b,  HasKind b
         , SymVal c,  HasKind c
         , SymVal d,  HasKind d
         , SymVal e,  HasKind e
         , SymVal f,  HasKind f
         , SymVal g,  HasKind g
         , SymVal h,  HasKind h
         , SatModel r, HasKind r
         ) => SMTFunction ((SBV a, SBV b, SBV c, SBV d, SBV e, SBV f, SBV g, SBV h) -> SBV r) (a, b, c, d, e, f, g, h) r
         where
  sexprToArg _ [a0, a1, a2, a3, a4, a5, a6, a7] = contextState >>= getSInfo >>= \si -> pure $ (,,,,,,,) <$> sexprToVal si a0 <*> sexprToVal si a1 <*> sexprToVal si a2 <*> sexprToVal si a3 <*> sexprToVal si a4 <*> sexprToVal si a5 <*> sexprToVal si a6 <*> sexprToVal si a7
  sexprToArg _ _                                = pure Nothing

  smtFunType _ = SBVType [kindOf (Proxy @a), kindOf (Proxy @b), kindOf (Proxy @c), kindOf (Proxy @d), kindOf (Proxy @e), kindOf (Proxy @f), kindOf (Proxy @g), kindOf (Proxy @h), kindOf (Proxy @r)]

  smtFunSaturate f = f ( mkSaturatingArg (kindOf (Proxy @a))
                       , mkSaturatingArg (kindOf (Proxy @b))
                       , mkSaturatingArg (kindOf (Proxy @c))
                       , mkSaturatingArg (kindOf (Proxy @d))
                       , mkSaturatingArg (kindOf (Proxy @e))
                       , mkSaturatingArg (kindOf (Proxy @f))
                       , mkSaturatingArg (kindOf (Proxy @g))
                       , mkSaturatingArg (kindOf (Proxy @h))
                       )

-- | Generalization of 'Data.SBV.Control.getFunction'
getFunction :: (MonadIO m, MonadQuery m, SolverContext m, MonadSymbolic m, SymVal a, SymVal r, SMTFunction fun a r)
            => fun -> m (Either (String, (Bool, Maybe [String], SExpr))  ([(a, r)], r))
getFunction f = do ((nm, args), isCurried) <- smtFunName f
                   requireModel "getFunction"

                   let cmd = "(get-value (" <> T.pack nm <> "))"
                       bad = unexpected "getFunction" cmd "a function value" Nothing

                   r <- ask cmd

                   si <- contextState >>= getSInfo

                   e <- parseBinding nm r bad
                   mbAssocs <- sexprToFun f nm (formatFunctionResponse e r nm isCurried args, e)
                   case mbAssocs of
                     Right assocs -> pure $ Right assocs
                     Left  raw    -> do
                        let rawRes = Left (raw, (isCurried, args, e))
                        mbPVS <- pointWiseExtract nm (smtFunType f)
                        case mbPVS of
                          Just ps -> do rs <- convert si ps
                                        case rs of
                                           Just x  -> pure $ Right x
                                           Nothing -> pure rawRes
                          Nothing -> pure rawRes
    where convert si (vs, d) = do ps <- mapM (sexprPoint si) vs
                                  pure $ (,) <$> sequenceA ps <*> sexprToVal si d

          sexprPoint si (as, v) = do mbA <- sexprToArg f as
                                     pure $ (,) <$> mbA <*> sexprToVal si v

-- | Get the value of a term, but in CV form. Used internally. The model-index, in particular is extremely Z3 specific!
getValueCVHelper :: (MonadIO m, MonadQuery m) => Maybe Int -> SV -> m CV
getValueCVHelper mbi s
  | s == trueSV
  = pure trueCV
  | s == falseSV
  = pure falseCV
  | True
  = extractValue mbi (show s) (kindOf s)

-- | "Make up" a CV for this type. Like zero, but smarter.
defaultKindedValue :: Kind -> CV
defaultKindedValue k = CV k $ cvt k
  where cvt :: Kind -> CVal
        cvt (KVar s)         = error ("defaultKindedValue: Unexpected kind: " ++ s)
        cvt KBool            = CInteger 0
        cvt KBounded{}       = CInteger 0
        cvt KUnbounded       = CInteger 0
        cvt KReal            = CAlgReal 0
        cvt KFloat           = CFloat 0
        cvt KDouble          = CDouble 0
        cvt KRational        = CRational 0
        cvt (KFP eb sb)      = CFP (fpZero False eb sb)
        cvt KChar            = CChar '\NUL'                -- why not?
        cvt KString          = CString ""
        cvt (KList  _)       = CList []
        cvt (KSet  _)        = CSet $ RegularSet Set.empty -- why not? Arguably, could be the universal set
        cvt (KTuple ks)      = CTuple $ map cvt ks
        cvt (KArray  _  k2)  = CArray $ ArrayModel [] (cvt k2)

        cvt (KApp s _)       = error ("defaultKindedValue not supported for ADT app: " ++ s) -- tough luck

        -- For ADTs, just return the first element if there's any
        cvt (KADT s _ cstrs) = case cstrs of
                                 []            -> error ("defaultKindedValue not supported for ADT: "     ++ s) -- tough luck
                                 ((c, ks) : _) -> CADT (c, [(k, cvt fk) | fk <- ks])

-- | Go from an SExpr directly to a value
sexprToVal :: forall a. SymVal a => SInfo -> SExpr -> Maybe a
sexprToVal si e = fromCV <$> recoverKindedValue si (kindOf (Proxy @a)) e

-- | Recover a given solver-printed value with a possible interpretation
recoverKindedValue :: SInfo -> Kind -> SExpr -> Maybe CV
recoverKindedValue si k e =
    case k of
      KVar{}      -> error $ "Data.SBV.recoverKindedValue: Unexpected var kind: " ++ show k

      KApp n ks   -> case [(s, ps, cstrs) | KADT s ps cstrs <- sInfoKinds si, s == n] of
                       [(s, ps, cstr)]
                         | length ks == length ps -> recoverKindedValue si (KADT s (zip (map fst ps) ks) cstr) e
                       xs -> error $ unlines [ "Data.SBV.recoverKindedValue: Can't uniquely locate reference to ADT: "
                                             , "***"
                                             , "*** ADT    : " ++ show n
                                             , "*** Params : " ++ show ks
                                             , "*** Matched: " ++ show xs
                                             , "*** Expr   : " ++ show e
                                             , "***"
                                             , "*** Please report this as a bug."
                                             ]

      KBool       | ENum (i, _, _) <- e   -> Just $ mkConstCV k i
                  | True                  -> Nothing

      KBounded{}  | ENum (i, _, _) <- e   -> Just $ mkConstCV k i
                  | True                  -> Nothing

      KUnbounded  | ENum (i, _, _) <- e   -> Just $ mkConstCV k i
                  | True                  -> Nothing

      KReal       | ENum (i, _, _) <- e   -> Just $ mkConstCV k i
                  | EReal i        <- e   -> Just $ CV KReal (CAlgReal i)
                  | True                  -> interpretInterval e

      -- Instantiate fields for decoding only. The model value may be sent back
      -- to the solver by allSat, where registration needs the original schema
      -- and its dependencies.
      KADT nm dict def                    -> let k' = KADT nm dict [(c, map (substituteADTVars nm dict) ks) | (c, ks) <- def]
                                             in Just $ CV k $ CADT $ interpretADT k' e

      KFloat      | ENum (i, _, _) <- e   -> Just $ mkConstCV k i
                  | EFloat i       <- e   -> Just $ CV KFloat (CFloat i)
                  | True                  -> Nothing

      KDouble     | ENum (i, _, _) <- e   -> Just $ mkConstCV k i
                  | EDouble i      <- e   -> Just $ CV KDouble (CDouble i)
                  | True                  -> Nothing

      KFP eb sb   | ENum (i, _, _)   <- e -> Just $ CV k $ CFP $ fpFromInteger eb sb i
                  | EFloat f         <- e -> Just $ CV k $ CFP $ fpFromFloat   eb sb f
                  | EDouble d        <- e -> Just $ CV k $ CFP $ fpFromDouble  eb sb d
                  | EFloatingPoint c <- e -> Just $ CV k $ CFP c
                  | True                  -> Nothing

      KChar       | EApp [ECon "_", ECon "Char", ENum (n, _, _)] <- e
                  , 0 <= n, n <= toInteger (ord maxSMTChar)
                                          -> Just $ CV KChar $ CChar $ chr (fromInteger n)
                  | True                  -> Nothing

      KString                             -> CV KString . CString <$> stringValue e

      KRational   | ENum (i, _, _) <- e   -> Just $ mkConstCV k i
                  | EReal i        <- e
                  , isExactRational i     -> Just $ CV k $ CRational $ toRational i
                  | True                  -> Nothing
      KList ek                            -> Just $ CV k $ CList     $ interpretList ek        e
      KSet ek                             -> Just $ CV k $ CSet      $ interpretSet ek         e
      KTuple{}                            -> Just $ CV k $ CTuple    $ interpretTuple          e
      KArray k1 k2                        -> Just $ CV k $ CArray    $ interpretArray    k1 k2 e

  where stringLike xs = length xs >= 2 && "\"" `isPrefixOf` xs && "\"" `isSuffixOf` xs

        -- Make sure strings are really strings
        interpretString xs
          | not (stringLike xs)
          = error $ "Expected a string constant with quotes, received: <" ++ xs ++ ">"
          | True
          = qfsToString $ drop 1 (init xs)

        -- Z3 5.5.0 can compress repeated substrings and subsequences in models.
        -- Decode each quoted fragment separately, before concatenating it.
        stringValue (ECon s)                                       = Just $ interpretString s
        stringValue (EApp (ECon "str.++" : xs))                    = concat <$> mapM stringValue xs
        stringValue (EApp [ECon "str.power", s, ENum (n, _, _)])
          | n >= 0                                                 = concat . genericReplicate n <$> stringValue s
        stringValue _                                              = Nothing

        interpretList ek topExpr = walk topExpr
          where walk (EApp [ECon "as", v, _])      = walk v
                walk (ECon "seq.empty")            = []
                walk (EApp [ECon "seq.unit", v])   = case recoverKindedValue si ek v of
                                                       Just w -> [cvVal w]
                                                       Nothing -> error $ "Cannot parse a sequence item of kind " ++ show ek ++ " from: " ++ show v ++ extra v
                walk (EApp (ECon "seq.++" : rest)) = concatMap walk rest
                walk (EApp [ECon "seq.power", xs, ENum (n, _, _)])
                  | n >= 0                         = concat $ genericReplicate n (walk xs)
                walk cur                           = error $ "Expected a sequence constant, but received: " ++ show cur ++ extra cur

                extra cur | show cur == t = ""
                          | True          = "\nWhile parsing: " ++ t
                          where t = show topExpr

        -- Essentially treat sets as functions, since we do allow for store associations
        interpretSet ke setExpr = case parseSExprFunction setExpr of
             Just (Right assocs) -> decode assocs
             _                   -> tbd "Expected a set value, but couldn't decipher the solver output."

           where tbd :: String -> a
                 tbd w = error $ unlines [ ""
                                         , "*** Data.SBV.interpretSet: Unable to process solver output."
                                         , "***"
                                         , "*** Kind    : " ++ show (KSet ke)
                                         , "*** Received: " ++ show setExpr
                                         , "*** Reason  : " ++ w
                                         , "***"
                                         , "*** This is either a bug or something SBV currently does not support."
                                         , "*** Please report this as a feature request!"
                                         ]


                 isTrue (ENum (1, Nothing, True)) = True
                 isTrue (ENum (0, Nothing, True)) = False
                 isTrue bad                 = tbd $ "Non-boolean membership value seen: " ++ show bad

                 -- A true default with finitely many exclusions still includes irrational keys.
                 decode (args, r)
                   | isTrue r, containsRationalIn (sInfoKinds si) ke
                   = tbd "Invalid set model: default membership includes irrational values in a Rational field."
                   | isTrue r = ComplementSet $! Set.fromList [x | (x, False) <- concatMap contents args]
                   | True     = RegularSet    $! Set.fromList [x | (x, True)  <- concatMap contents args]

                 -- The solver indexes the set by reals. An irrational key may occur
                 -- in the model, but the membership constraint requires it to map to false.
                 contents ([x], r)
                   | isInvalidSetKey si ke x
                   = if isTrue r then tbd $ "Invalid set model: member has an irrational value in a Rational field: " ++ show x
                                 else []
                   | True = case recoverKindedValue si ke x of
                              Just v  -> [(cvVal v, isTrue r) | cvVal v `notElem` setNonElements ke]
                              Nothing -> tbd $ "Unexpected value for kind: " ++ show (x, ke)
                 contents bad = tbd $ "Multi-valued set member seen: " ++ show bad

        interpretTuple te = walk (1 :: Int) (zipWith (recoverKindedValue si) ks args) []
                where (ks, n) = case k of
                                  KTuple eks -> (eks, length eks)
                                  _          -> error $ unlines [ "Impossible: Expected a tuple kind, but got: " ++ show k
                                                                , "While trying to parse: " ++ show te
                                                                ]

                      -- | Convert a sexpr of n-tuple to constituent sexprs. Accept both plain and ascribed constructors.
                      args = try te
                        where -- Z3 way
                              try (EApp (ECon f : as)) = case splitAt (T.length "mkSBVTuple") f of
                                                             ("mkSBVTuple", c) | all isDigit c && read c == n && length as == n -> as
                                                             _  -> bad
                              -- Ascribed constructor
                              try  (EApp (EApp [ECon "as", ECon f, _] : as)) = try (EApp (ECon f : as))
                              try  _ = bad
                              bad = error $ "Data.SBV.sexprToTuple: Impossible: Expected a constructor for " ++ show n ++ " tuple, but got: " ++ show te

                      walk _ []           sofar = reverse sofar
                      walk i (Just el:es) sofar = walk (i+1) es (cvVal el : sofar)
                      walk i (Nothing:_)  _     = error $ unlines [ "Couldn't parse a tuple element at position " ++ show i
                                                                  , "Kind: " ++ show k
                                                                  , "Expr: " ++ show te
                                                                  ]

        -- Intervals, for dReal
        interpretInterval expr = case expr of
                                   EApp [ECon "interval", lo, hi] -> do vlo <- getBorder lo
                                                                        vhi <- getBorder hi
                                                                        pure $ CV KReal (CAlgReal (AlgInterval vlo vhi))
                                   _                              -> Nothing
          where getBorder (EApp [ECon "open",   v]) = recoverKindedValue si KReal v >>= border OpenPoint
                getBorder (EApp [ECon "closed", v]) = recoverKindedValue si KReal v >>= border ClosedPoint
                getBorder _                         = Nothing

                border b (CV KReal (CAlgReal (AlgRational True v))) = pure $ b v
                border _ other                                      = error $ "Data.SBV.interpretInterval.border: Expected a real-valued sexp, but received: " ++ show other

        -- Essentially treat sets as functions, since we do allow for store associations
        interpretArray k1 k2 expr = case parseSExprFunction expr of
                                      Just (Right ascs) -> decode ascs
                                      _                 -> tbd "Expected a set value, but couldn't decipher the solver output."

           where tbd :: String -> a
                 tbd w = error $ unlines [ ""
                                         , "*** Data.SBV.interpretArray: Unable to process solver output."
                                         , "***"
                                         , "*** Kind    : " ++ show k
                                         , "*** Received: " ++ show e
                                         , "*** Reason  : " ++ w
                                         , "***"
                                         , "*** This is either a bug or something SBV currently does not support."
                                         , "*** Please report this as a feature request!"
                                         ]

                 decode (args, d) = ArrayModel [(cvt k1 l, cvt k2 [r]) | (l, r) <- args] (cvt k2 [d])
                   where cvt ek [v] = case recoverKindedValue si ek v of
                                         Just (CV _ x) -> x
                                         _             -> tbd $ "Cannot convert value: " ++ show v
                         cvt _ vs   = tbd $ "Unexpected function-like-value as array index" ++ show vs

        interpretADT :: Kind -> SExpr -> (String, [(Kind, CVal)])
        interpretADT adtK@(KADT _ _ cks) expr
           | isUninterpreted adtK
           = case removeAS expr of
               ECon s -> (simplifyECon s, [])
               _      -> bad ["Unexpected expression value for uninterpreted kind."]
           | Just ks <- cstr `lookup` cks
           = if length fs == length ks
             then (cstr, zipWith convert (zip [1..] ks) fs)
             else bad ["Mismatching field count: " ++ show (fs, ks)]
           | True
           = bad ["Cannot find constructor in the kind: " ++ show (cstr, adtK)]
          where cstr | isRoundingMode adtK = roundingModeName raw
                     | True                = raw
                (raw, fs) = case removeAS expr of
                              ECon c             -> (c, [])
                              EApp (ECon c : cs) -> (c, cs)
                              _                  -> bad ["Unexpected expression value; does not start with a constructor."]

                -- Drop the "as" annotation off the constructor, if we have one. Note that we
                -- only strip in the head position: The fields are recovered by a recursive
                -- call to 'recoverKindedValue', which deals with their own annotations. (Do
                -- not be tempted to recurse into the fields here: That would corrupt values
                -- whose annotation is load bearing, e.g., sets and arrays, which are printed
                -- using the ((as const (Array A B)) v) form.)
                removeAS :: SExpr -> SExpr
                removeAS (EApp [ECon "as", i, _]) = removeAS i
                removeAS (EApp (f@EApp{} : as))   = EApp (removeAS f : as)
                removeAS ae                       = ae

                bad :: [String] -> a
                bad extras = error $ unlines $ [ "Data.SBV.interpretADT: Cannot recover ADT value from solver output."
                                               , "   Kind: " ++ show adtK
                                               , "   Expr: " ++ show expr
                                               ] ++ extras

                convert :: (Int, Kind) -> SExpr -> (Kind, CVal)
                convert (i, fk) f = case recoverKindedValue si fk f of
                                      Just (CV kv v) -> (kv, v)
                                      Nothing        -> bad ["Couldn't convert field " ++ show i ++ ": " ++ show (fk, f)]

        interpretADT someK expr = error $ unlines [ "Data.SBV.interpretADT: Expected an ADT kind, but got something else."
                                                  , "   Expr: " ++ show expr
                                                  , "   Kind: " ++ show someK
                                                  ]

-- | Does a set key contain an irrational value in a Rational field?
-- A truncated decimal is inconclusive. Leave it to 'recoverKindedValue'
-- to report any decoding failure.
isInvalidSetKey :: SInfo -> Kind -> SExpr -> Bool
isInvalidSetKey si = go
  where go k e = case k of
          KRational | EReal AlgPolyRoot{} <- e -> True

          KApp n ks        -> case [(nm, ps, cstrs) | KADT nm ps cstrs <- sInfoKinds si, nm == n] of
                                [(nm, ps, cstrs)] | length ks == length ps -> go (KADT nm (zip (map fst ps) ks) cstrs) e
                                _                                          -> False

          KADT nm dict def -> case dropAs e of
                                EApp (ECon c : fs) | Just fks <- c `lookup` def, length fks == length fs
                                  -> or $ zipWith go (map (substituteADTVars nm dict) fks) fs
                                _ -> False

          KTuple ks        -> case dropAs e of
                                EApp (ECon c : fs) | "mkSBVTuple" `isPrefixOf` c, length fs == length ks -> or $ zipWith go ks fs
                                _                                                                      -> False

          KList ek         -> any (go ek) (items e)

          _                -> False

        -- Drop the type ascription off of a constructor, if there is one
        dropAs (EApp [ECon "as", i, _]) = dropAs i
        dropAs (EApp (f@EApp{} : as))   = EApp (dropAs f : as)
        dropAs o                        = o

        -- The elements of a sequence
        items (EApp [ECon "as", v, _])      = items v
        items (EApp [ECon "seq.unit", v])   = [v]
        items (EApp (ECon "seq.++" : rest)) = concatMap items rest
        items _                             = []

-- | Generalization of 'Data.SBV.Control.getValueCV'
getValueCV :: (MonadIO m, MonadQuery m) => Maybe Int -> SV -> m CV
getValueCV mbi s
  | kindOf s == KReal = readRealValue (show s) (getValueCVHelper mbi s)
  | True              = getValueCVHelper mbi s

-- Solvers can rewrite the echoed let term. Require exactly one pair, and
-- retain the strict name check in extractValue for ordinary model reads.
getLocalValue :: (MonadIO m, MonadQuery m) => Kind -> T.Text -> m CV
getLocalValue k term
  | k == KReal = readRealValue (T.unpack term) readTerm
  | True       = readTerm
  where readTerm = do
          let cmd = "(get-value (" <> term <> "))"
              bad = unexpected "get-value" cmd ("a value binding for kind: " ++ show k) Nothing
          r <- ask cmd
          si <- queryState >>= getSInfo
          parse r bad $ \case
            EApp [EApp [_, val]] | Just cv <- recoverKindedValue si k val -> pure cv
            _ -> bad r Nothing

readRealValue :: (MonadIO m, MonadQuery m) => String -> m CV -> m CV
readRealValue term readTerm = do
       cfg <- getConfig
       -- Only Z3 currently sets supportsApproxReals. This path requires
       -- its nonstandard :pp.decimal and :pp.decimal_precision options.
       if not (supportsApproxReals (capabilities (solver cfg)))
          then readTerm
          else do send True "(set-option :pp.decimal false)"
                  rep1 <- readTerm
                  send True   "(set-option :pp.decimal true)"
                  send True $ "(set-option :pp.decimal_precision " <> showText (printRealPrec cfg) <> ")"
                  rep2 <- readTerm

                  -- Do not leave decimals on: Whatever is read next has to come as it is. A rational, by itself
                  -- or inside something else, is not recognized as one if it comes as a decimal that is cut off.
                  send True "(set-option :pp.decimal false)"

                  let bad = unexpected "getValueCV" "get-value" ("a real-valued binding for " ++ term) Nothing (show (rep1, rep2)) Nothing

                  case (rep1, rep2) of
                    (CV KReal (CAlgReal a), CV KReal (CAlgReal b)) -> pure $ CV KReal (CAlgReal (mergeAlgReals ("Cannot merge real-values for " ++ term) a b))
                    _                                              -> bad

-- | Retrieve value from the solver
extractValue :: forall m. (MonadIO m, MonadQuery m) => Maybe Int -> String -> Kind -> m CV
extractValue mbi nm k = do
       let modelIndex = case mbi of
                          Nothing -> ""
                          Just i  -> " :model_index " ++ show i

           cmd        = "(get-value (" <> T.pack nm <> ")" <> T.pack modelIndex <> ")"

           bad = unexpected "get-value" cmd ("a value binding for kind: " ++ show k) Nothing

       r <- ask cmd

       si <- queryState >>= getSInfo

       let recover val = case recoverKindedValue si k val of
                           Just cv -> pure cv
                           Nothing -> bad r Nothing

       parseBinding nm r bad >>= recover

-- | Generalization of 'Data.SBV.Control.getUICVal'
getUICVal :: forall m. (MonadIO m, MonadQuery m) => Maybe Int -> (String, (Bool, Maybe [String], SBVType)) -> m CV
getUICVal mbi (nm, (_, _, t)) = case t of
                                 SBVType [k] -> extractValue mbi nm k
                                 _           -> error $ "SBV.getUICVal: Expected to be called on an uninterpreted value of a base type, received something else: " ++ show (nm, t)

-- | Generalization of 'Data.SBV.Control.getUIFunCVAssoc'
getUIFunCVAssoc :: forall m. (MonadIO m, MonadQuery m) => Maybe Int -> (String, (Bool, Maybe [String], SBVType)) -> m (Either String ([([CV], CV)], CV))
getUIFunCVAssoc mbi ui = first fst <$> getUIFunInterpretation mbi ui

-- A non-table interpretation has two uses. Show the Haskell rendering
-- in the model, but keep the original SMT-LIB for blocking it in allSat.
type FunctionInterpretation = Either (String, String) ([([CV], CV)], CV)

getUIFunInterpretation :: (MonadIO m, MonadQuery m) => Maybe Int -> (String, (Bool, Maybe [String], SBVType)) -> m FunctionInterpretation
getUIFunInterpretation mbi (nm, (isCurried, mbArgs, typ)) = do
  let modelIndex = case mbi of
                     Nothing -> ""
                     Just i  -> " :model_index " ++ show i

      cmd        = "(get-value (" <> T.pack nm <> ")" <> T.pack modelIndex <> ")"

      bad        = unexpected "get-value" cmd "a function value" Nothing

  r <- ask cmd

  si <- queryState >>= getSInfo

  let (ats, rt) = case typ of
                    SBVType as | length as > 1 -> (init as, last as)
                    _                          -> error $ "Data.SBV.getUIFunCVAssoc: Expected a function type, got: " ++ show typ

  let convert (vs, d) = (,) <$> mapM toPoint vs <*> toRes d
      toPoint (as, v)
         | length as == length ats = (,) <$> zipWithM (recoverKindedValue si) ats as <*> toRes v
         | True                    = error $ "Data.SBV.getUIFunCVAssoc: Mismatching type/value arity, got: " ++ show (as, ats)

      toRes :: SExpr -> Maybe CV
      toRes = recoverKindedValue si rt

      -- if we fail to parse, we'll return this answer as the string
      fallBack e = (formatFunctionResponse e r nm isCurried mbArgs, r)

      -- In case we end up in the pointwise scenario, boolify the result
      -- as that's the only type we support here.
      tryPointWise e = do mbSExprs <- pointWiseExtract nm typ
                          case mbSExprs of
                            Nothing     -> pure $ Left $ fallBack e
                            Just sExprs -> pure $ maybe (Left $ fallBack e) Right (convert sExprs)

  e <- parseBinding nm r bad
  case parseSExprFunction e of
    Just (Right assocs)
      | Just res <- convert assocs -> pure (Right res)
      | True                       -> tryPointWise e
    Just (Left nm')
      | unBar nm == unBar nm'       -> pure (Right ([], defaultKindedValue rt))
      | True                       -> bad r Nothing
    Nothing                        -> tryPointWise e

-- | Generalization of 'Data.SBV.Control.checkSat'
checkSat :: (MonadIO m, MonadQuery m) => m CheckSatResult
checkSat = do cfg <- getConfig
              checkSatUsing $ satCmd cfg

-- | Generalization of 'Data.SBV.Control.checkSatUsing'
checkSatUsing :: (MonadIO m, MonadQuery m) => String -> m CheckSatResult
checkSatUsing cmd = do checkInfiniteCases
                       rawCheckSat cmd

-- | Make sure the values that might be infinite are in fact finite, in the context we are in. Such values
-- are noted down together with the condition that makes them infinite, see @infiniteWhen@ in "Data.SBV.List".
-- We ask the solver if any of these conditions can hold together with what is asserted so far. If so, we bail
-- out: The result we would get could depend on an infinite value, which we cannot represent. We do this
-- once before the goal of a proof or a satisfiability problem is asserted (see @executeQuery@), so only the
-- constraints count; and then before each call to check-sat, since such values can also be created in a query.
checkInfiniteCases :: (MonadIO m, MonadQuery m) => m ()
checkInfiniteCases = do
   st    <- queryState
   cases <- io $ readIORef (rInfiniteCases st)

   unless (null cases) $ do
     cfg <- getConfig
     sv  <- inNewContext (\s -> svToSV s (foldr1 svOr (map snd cases)))

     r <- inNewAssertionStack $ do
            send True $ "(assert " <> showText sv <> ")"
            rawCheckSat (satCmd cfg)

     case r of
       Unsat -> pure ()
       _     -> error $ unlines $ [ ""
                                  , "*** Data.SBV: An enumeration might be infinite:"
                                  , "***"
                                  ]
                               ++ [ "***   " ++ w | w <- nub (map fst cases)]
                               ++ [ "***"
                                  , "*** The list [x, y .. z] is infinite when the step is zero (i.e., x == y)"
                                  , "*** and x <= z. Likewise for [x, y ..] over a bounded type, when x == y."
                                  , "*** SBV can only work with finite lists, and it could not rule this"
                                  , "*** case out" ++ (case r of {Unk -> " (the solver said unknown)."; _ -> "."})
                                  , "***"
                                  , "*** Make sure the step cannot be zero, by adding a constraint (e.g., constrain $ x ./= y),"
                                  , "*** or by using a constant step. Note that only the constraints are considered, not"
                                  , "*** the property itself: An implication will not do. Alternatively, use TP (see Data.SBV.TP),"
                                  , "*** which keeps track of the results that depend on infinite values."
                                  ]

-- | Send check-sat to the solver, and interpret the result.
rawCheckSat :: (MonadIO m, MonadQuery m) => String -> m CheckSatResult
rawCheckSat cmd   = do let bad = unexpected "checkSat" (T.pack cmd) "one of sat/unsat/unknown" Nothing

                           -- Sigh.. Ignore some of the pesky warnings. We only do it as an exception here.
                           ignoreList = ["WARNING: optimization with quantified constraints is not supported"]

                       r <- askIgnoring (T.pack cmd) ignoreList

                       -- query for the precision if supported
                       let getPrecision = do cfg <- getConfig
                                             case supportsDeltaSat (capabilities (solver cfg)) of
                                               Nothing -> pure Nothing
                                               Just o  -> Just <$> ask (T.pack o)

                       result <- parse r bad $ \case ECon "sat"       -> pure Sat
                                                     ECon "unsat"     -> pure Unsat
                                                     ECon "unknown"   -> pure Unk
                                                     ECon "delta-sat" -> DSat <$> getPrecision
                                                     _                -> bad r Nothing
                       recordCheckSatResult result
                       pure result

-- | Include optimization trackers only when the solver has their defining
-- equalities. Goals are registered together, and safe registers none.
getTopLevelInputs :: (MonadIO m, MonadQuery m) => m UserInputs
getTopLevelInputs = do
  State{rinps} <- queryState
  Inputs{userInputs, internInputs} <- liftIO $ readIORef rinps
  QueryState{queryObjectives} <- getQueryState
  pure $ if null queryObjectives then userInputs else userInputs <> internInputs

-- | Get observables, i.e., those explicitly labeled by the user with a call to 'Data.SBV.observe'.
getObservables :: (MonadIO m, MonadQuery m) => m [(Name, CV)]
getObservables = do requireModel "getObservables"
                    os <- getObservablesAtIndex Nothing
                    pure [(n, v) | (n, Just v) <- os]

-- Independent objectives can have different models, including their observables.
-- Keep hidden labels until model names have been assigned, so observeIf cannot
-- change another value's name between models.
getObservablesAtIndex :: (MonadIO m, MonadQuery m) => Maybe Int -> m [(Name, Maybe CV)]
getObservablesAtIndex mbi = do
  State{rObservables} <- queryState

  rObs <- liftIO $ readIORef rObservables

  -- This intentionally reverses the result; since 'rObs' stores in reversed order
  let walk []             !sofar = pure sofar
      walk ((n, f, s):os) !sofar = do cv <- getValueCV mbi s
                                      let !v = if f cv then Just cv else Nothing
                                      walk os ((n, v) : sofar)

  walk (F.toList rObs) []

-- Assign names in priority order, independently of the order required by
-- positional model extraction. Reserve all explicit names before generating
-- suffixes, including those on conditional observations.
modelValues :: [(String, CV)] -> [(String, CV)] -> [(String, Maybe CV)]
            -> ([(String, CV)], [(String, CV)], [(String, CV)])
modelValues inputs constants observations = (ins, cs, [(n, v) | (n, Just v) <- os])
  where reserved           = Set.fromList (map fst inputs ++ map fst constants ++ map fst observations)
        (afterInputs, ins) = mapAccumL assign Map.empty inputs
        (afterConsts, cs)  = mapAccumL assign afterInputs constants
        (_, os)            = mapAccumL assign afterConsts observations

        assign next pair@(n, v) = maybe (Map.insert n (0 :: Int) next, pair) fresh (Map.lookup n next)
          where fresh i | candidate `Set.member` reserved = fresh (i+1)
                        | True                            = (Map.insert n (i+1) next, (candidate, v))
                  where candidate = n ++ "_" ++ show i

-- | Get UIs, both constants and functions. This call returns both the before and after query ones.
-- Generalization of 'Data.SBV.Control.getUIs'.
getUIs :: forall m. (MonadIO m, MonadQuery m) => m [(String, (Bool, Maybe [String], SBVType))]
getUIs = do State{rUIMap, rDefns} <- queryState
            -- Definitions are tracked in the UI map as well, but they are not uninterpreted.
            defineSet <- Map.keysSet <$> io (readIORef rDefns)

            -- The global map includes registrations made during the query.
            uis <- io $ readIORef rUIMap
            pure $ Map.toList $ Map.withoutKeys uis defineSet

-- | Return all satisfying models.
getAllSatResult :: forall m. (MonadIO m, MonadQuery m, SolverContext m) => m AllSatResult
getAllSatResult = do queryDebug ["*** Checking Satisfiability, all solutions.."]

                     cfg <- getConfig
                     unless (supportsCustomQueries (capabilities (solver cfg))) $
                        error $ unlines [ ""
                                        , "*** Data.SBV: Backend solver " ++ show (name (solver cfg)) ++ " does not support custom queries."
                                        , "***"
                                        , "*** Custom query support is needed for allSat functionality."
                                        , "*** Please use a solver that supports this feature."
                                        ]

                     topState@State{rUsedKinds, rPartitionVars, rProgInfo} <- queryState

                     progInfo <- liftIO $ readIORef rProgInfo
                     ki       <- liftIO $ readIORef rUsedKinds

                     allModelInputs    <- getTopLevelInputs
                     allUninterpreteds <- getUIs
                     partitionVars     <- liftIO $ readIORef rPartitionVars

                     -- Keep the SMT spelling for queries and blocking clauses. Only
                     -- the model filter and the returned model use the original names.
                     let visibleUIs = [u | u@(nm, _) <- allUninterpreteds, not (mustIgnoreVar cfg (T.pack (unBar nm)))]
                         allUiFuns  = [u | allSatTrackUFs cfg, u@(_, (_, _, SBVType as)) <- visibleUIs, length as > 1]
                         allUiRegs  = [u | u@(_, (_, _, SBVType [_])) <- visibleUIs]

                         -- We can only "allSat" if all component types themselves are interpreted. (Otherwise
                         -- there is no way to reflect back the values to the solver.)
                         collectAcceptable []                     sofar = pure sofar
                         collectAcceptable ((nm, (_, _, t)):rest) sofar
                           | allSatTracksFunction t
                           = collectAcceptable rest (nm : sofar)
                           | True
                           = do queryDebug [ "*** SBV.allSat: Uninterpreted function: " <> T.pack nm <> " :: " <> showText t
                                           , "*** Will *not* be used in allSat considerations since its type"
                                           , "*** has uninterpreted sorts present."
                                           ]
                                collectAcceptable rest sofar

                     uiFuns <- reverse <$> collectAcceptable allUiFuns []

                     -- If there are uninterpreted functions, arrange so that z3's pretty-printer flattens things out
                     -- as cex's tend to get larger
                     unless (null uiFuns) $
                        let solverCaps = capabilities (solver cfg)
                        in F.for_ (supportsFlattenedModels solverCaps) (mapM_ (send True . T.pack))

                     let usorts = [s | us@(KADT s _ _) <- Set.toAscList ki, isUninterpreted us]

                     unless (null usorts) $ queryDebug [ "*** SBV.allSat: Uninterpreted sorts present: " <> T.pack (unwords usorts)
                                                       , "***             SBV will use equivalence classes to generate all-satisfying instances."
                                                       ]

                     -- Drop the things that are not model vars or internal
                     let mkSVal nm@(getSV -> sv) = (SVal (kindOf sv) (Right (cache (const (pure sv)))), nm)
                     let extractVars :: S.Seq (SVal, NamedSymVar)
                         extractVars = mkSVal <$> S.filter (not . mustIgnoreVar cfg . getUserName) allModelInputs

                         vars :: S.Seq (SVal, NamedSymVar)
                         vars = case partitionVars of
                                  [] -> extractVars
                                  pv -> mkSVal <$> S.filter (\k -> getUserName' k `elem` pv) allModelInputs

                     -- We can go fast using the disjoint model trick if things are simple enough:
                     --     - No uninterpreted functions (uninterpreted values are OK)
                     --     - No uninterpreted sorts
                     --     - No quantifiers
                     --
                     -- Why can't we support the above?
                     --     - Uninterpreted functions: There is no (standard) way to define a function as a literal in SMTLib.
                     --     Some solvers support lambda, but this isn't common/reliable yet.
                     --     - Uninterpreted sort: There's no way to access the value the solver assigns to an uninterpreted sort.
                     --     - Quantifiers: Too complicated!
                     --
                     -- So, if these two things are present, we go the "slow" route, by repeatedly rejecting the
                     -- previous model and asking for a new one. If they don't exist (which is the common case anyhow)
                     -- we use an idea due to z3 folks <https://z3prover.github.io/papers/programmingz3.html#sec-blocking-evaluations>
                     -- which splits the search space into disjoint models and can produce results much more quickly.
                     let isSimple = null allUiFuns && null usorts && not (hasQuants progInfo)

                         start = AllSatResult { allSatMaxModelCountReached  = False
                                              , allSatSolverReturnedUnknown = False
                                              , allSatSolverReturnedDSat    = False
                                              , allSatResults               = []
                                              }

                     -- partition-variables are only supported if simple
                     case partitionVars of
                       [] -> pure ()
                       xs -> unless isSimple $ error $ unlines [ ""
                                                               , "Data.SBV: Unsupported complex allSat call in the presence of partition-variables"
                                                               , ""
                                                               , "Partition variables are only supported when there are no uninterpreted"
                                                               , "functions or uninterpreted sorts."
                                                               , ""
                                                               , "Saw parition vars: " ++ unwords xs
                                                               ]

                     if isSimple
                        then do let mkVar :: (String, (Bool, Maybe [String], SBVType)) -> IO (SVal, NamedSymVar)
                                    mkVar (nm, (_, _, SBVType [k])) = do sv <- newExpr topState k (SBVApp (Uninterpreted (T.pack nm)) [])
                                                                         let sval = SVal k $ Right $ cache $ \_ -> pure sv
                                                                             nsv  = NamedSymVar sv (T.pack (unBar nm))
                                                                         pure (sval, nsv)
                                    mkVar nmt = error $ "Data.SBV: Impossible happened; allSat.mkVar. Unexpected: " ++ show nmt
                                uiVars <- io $ S.fromList <$> mapM mkVar allUiRegs
                                fastAllSat (S.length uiVars) allModelInputs (uiVars S.>< extractVars) (uiVars S.>< vars) cfg start
                        else    loop (allUiFuns, uiFuns) allUiRegs allModelInputs vars (not (null usorts)) cfg start

   where finalize cnt cfg sofar extra
                = when (allSatPrintAlong cfg) $ do
                    let notes = allSatFunctionNotes sofar
                    unless (null (allSatResults sofar)) $ io $ putStrLn $ case cnt - 1 of
                      1 | null notes && isNothing extra && not (allSatMaxModelCountReached sofar) -> "This is the only solution."
                        | True -> "Found one solution."
                      n -> "Found " ++ show n ++ " different solutions."
                    mapM_ (io . putStrLn) extra
                    mapM_ (io . putStrLn) notes

         -- Both enumeration algorithms must block a model by object equality,
         -- even when the floats distinguishing two models are inside another ADT.
         modelConstraint :: Bool -> SVal -> CV -> SVal
         modelConstraint reject sv cv
           | containsFloats k = let same = sv `svStrongEqual` val in if reject then svNot same else same
           | reject           = sv `svNotEqual` val
           | True             = sv `svEqual` val
           where k   = kindOf sv
                 val = SVal k (Left cv)

         -- Expose uninterpreted elements so they share a partition with all
         -- other occurrences of the same sort. A changed constructor or length
         -- already satisfies the blocking disjunction, so the values of selectors
         -- on a different constructor or past the end of a list do not matter.
         modelFields :: (SVal, CV) -> [(SVal, CV)]
         modelFields (root, value) = walk root value
           where defs = adtDefinitions (kindOf root)

                 walk sv cv@(CV k v)
                   | isUninterpreted k || not (hasUninterpretedSorts k) = [(sv, cv)]
                   | True = case (k, v) of
                       (KTuple ks, CTuple xs) ->
                         concat [walk (project fk (TupleAccess i (length ks)) []) (CV fk x)
                                | (i, (fk, x)) <- zip [1..] (zip ks xs)]
                       (KADT{}, CADT (c, fs)) ->
                         (project KBool (ADTOp (ADTTester ("is-" <> T.pack c) KBool)) [], trueCV)
                         : concat [walk (project fk (ADTOp (ADTAccessor field fk Nothing)) []) (CV fk x)
                                  | (i, (t, x)) <- zip [(1::Int)..] fs
                                  , let fk    = modelFieldKind defs t
                                        field = "get" <> T.pack c <> "_" <> showText i]
                       (KList ek, CList xs) ->
                         (project KUnbounded (SeqOp (SeqLen ek)) [], mkConstCV KUnbounded (length xs))
                         : concat [walk (project ek (SeqOp (SeqNth ek)) [svInteger KUnbounded i]) (CV ek x)
                                  | (i, x) <- zip [0..] xs]
                       (KSet{},   _) -> unsupported
                       (KArray{}, _) -> unsupported
                       _ -> error $ "Data.SBV.allSat: Unexpected model value: " ++ show cv
                   where project fk op args = SVal fk $ Right $ cache $ \st -> do
                                 vs <- mapM (svToSV st) (sv : args)
                                 newExpr st fk (SBVApp op vs)
                         unsupported = error $ "Data.SBV.allSat: Cannot block a model with an uninterpreted sort inside an array or set: " ++ show k

         -- Solver names for elements of an uninterpreted sort are local to
         -- one model. Block exactly its equality pattern, independently for
         -- each sort. Sorting by CV groups by kind first, then by value.
         partitionChanges :: [(SVal, CV)] -> [SVal]
         partitionChanges = concatMap changes . groupBy ((==) `on` (kindOf . snd)) . sortOn snd
           where changes vs = splits ++ merges
                   where classes = map (map fst) $ groupBy ((==) `on` snd) vs

                         -- A class splits if any member differs from its representative.
                         splits = [x `svNotEqual` y | x:xs <- classes, y <- xs]

                         -- Two classes merge if their representatives cease to be distinct.
                         merges = case [x | x:_ <- classes] of
                                    reps@(_:_:_) -> [svNot $ SVal KBool $ Right $ cache $ \st -> do
                                                       args <- mapM (svToSV st) reps
                                                       newExpr st KBool (SBVApp NotEqual args)]
                                    _            -> []

         fastAllSat :: Int -> S.Seq NamedSymVar -> S.Seq (SVal, NamedSymVar) -> S.Seq (SVal, NamedSymVar) -> SMTConfig -> AllSatResult -> m AllSatResult
         fastAllSat numConstants allInputs extractVars vars cfg start = do
                result <- io $ newIORef (0, start, False, Nothing)
                go result vars
                (found, sofar, _, extra) <- io $ readIORef result
                finalize (found+1) cfg sofar extra
                pure sofar

           where haveEnough have = case allSatMaxModelCount cfg of
                                     Just maxModels -> have >= maxModels
                                     _              -> False

                 go :: IORef (Int, AllSatResult, Bool, Maybe String) -> S.Seq (SVal, NamedSymVar) -> m ()
                 go finalResult = walk True
                   where shouldContinue = do (have, _, exitLoop, _) <- io $ readIORef finalResult
                                             pure $ not (exitLoop || haveEnough have)

                         walk :: Bool -> S.Seq (SVal, NamedSymVar) -> m ()
                         walk firstRun terms
                           | not firstRun && S.null terms
                           = pure ()
                           | True
                           = do mbCont <- do (have, sofar, exitLoop, _) <- io $ readIORef finalResult
                                             if exitLoop
                                                then pure Nothing
                                                else case allSatMaxModelCount cfg of
                                                       Just maxModels
                                                         | have >= maxModels -> do unless (allSatMaxModelCountReached sofar) $ do
                                                                                      queryDebug ["*** Maximum model count request of " <> showText maxModels <> " reached, stopping the search."]
                                                                                      when (allSatPrintAlong cfg) $ io $ putStrLn "Search stopped since model count request was reached."
                                                                                      io $ modifyIORef' finalResult $ \(h, s, _, m) -> (h, s{ allSatMaxModelCountReached = True }, True, m)
                                                                                   pure Nothing
                                                       _                     -> pure $ Just $ have+1

                                case mbCont of
                                  Nothing  -> pure ()
                                  Just cnt -> do
                                    queryDebug ["Fast allSat, Looking for solution " <> showText cnt]

                                    cs <- checkSat

                                    case cs of
                                      Unsat  -> pure ()

                                      Unk    -> do queryDebug ["*** Solver returned unknown, terminating query."]
                                                   io $ modifyIORef' finalResult $ \(h, s, _, _) -> (h, s{allSatSolverReturnedUnknown = True}, True, Just "[Solver returned unknown, terminating query.]")

                                      DSat _ -> do queryDebug ["*** Solver returned delta-sat, terminating query."]
                                                   io $ modifyIORef' finalResult $ \(h, s, _, _) -> (h, s{allSatSolverReturnedDSat = True}, True, Just "[Solver returned delta-sat, terminating query.]")

                                      Sat    -> do assocs <- mapM (\(sval, NamedSymVar sv n) -> do !cv <- getValueCV Nothing sv
                                                                                                   pure (sv, (n, (sval, cv)))) extractVars

                                                   bindings <- let grab i@(getSV -> sv) = case lookupInput fst sv assocs of
                                                                                            Just (_, (_, (_, cv))) -> pure (i, cv)
                                                                                            Nothing                -> do !cv <- getValueCV Nothing sv
                                                                                                                         pure (i, cv)
                                                               in if validationRequested cfg
                                                                  then Just <$> mapM grab allInputs
                                                                  else pure Nothing

                                                   obsvs <- getObservablesAtIndex Nothing

                                                   uiBindings <- getUIBindings Nothing

                                                   let values = [(T.unpack n, cv) | (_, (n, (_, cv))) <- F.toList assocs]
                                                       named | numConstants == 0 && null obsvs = values
                                                             | True                            = obs ++ consts ++ inps
                                                         where (us, xs)             = splitAt numConstants values
                                                               (inps, consts, obs) = modelValues xs us (first T.unpack <$> sortOn fst obsvs)

                                                       model = SMTModel { modelObjectives = []
                                                                        , modelBindings   = F.toList <$> bindings
                                                                        , modelAssocs     = named
                                                                        , modelUIFuns     = []
                                                                        , modelUIBindings = uiBindings
                                                                        }
                                                       currentResult = Satisfiable cfg model

                                                   io $ modifyIORef' finalResult $ \(h, s, e, m) -> let h' = h+1 in h' `seq` (h', s{allSatResults = currentResult : allSatResults s}, e, m)

                                                   when (allSatPrintAlong cfg) $ do
                                                        io $ putStrLn $ "Solution #" ++ show cnt ++ ":"
                                                        io $ putStrLn $ showModel cfg model

                                                   let findVal :: (SVal, NamedSymVar) -> (SVal, CV)
                                                       findVal (_, NamedSymVar sv nm) = case F.toList (S.filter (\(sv', _) -> sv == sv') assocs) of
                                                                                           [(_, (_, scv))] -> scv
                                                                                           _               -> error $ "Data.SBV: Cannot uniquely determine " ++ show nm ++ " in " ++ show assocs

                                                       cstr :: Bool -> (SVal, CV) -> m ()
                                                       cstr shouldReject (sv, cv) = constrain (SBV (modelConstraint shouldReject sv cv) :: SBool)

                                                       reject, accept :: (SVal, NamedSymVar) -> m ()
                                                       reject = cstr True  . findVal
                                                       accept = cstr False . findVal

                                                       scope :: (SVal, NamedSymVar) -> S.Seq (SVal, NamedSymVar) -> m () -> m ()
                                                       scope cur pres c = inNewAssertionStack $ do
                                                         reject cur
                                                         mapM_ accept pres
                                                         c

                                                   F.for_ [0 .. length terms - 1] $ \i -> do
                                                        sc <- shouldContinue
                                                        when sc $ do case S.splitAt i terms of
                                                                       (pre, rest@(cur S.:<| _)) -> scope cur pre $ walk False rest
                                                                       _                         -> error "Data.SBV.allSat: Impossible happened, ran out of terms!"

         -- All sat loop. This is slower, as it implements the reject-the-previous model and loop around logic. But
         -- it can handle uninterpreted sorts; so we keep it here as a fall-back.
         loop (allUiFuns, uiFunsToReject) allUiRegs allInputs vars hasUSorts cfg = go (1::Int)
           where go :: Int -> AllSatResult -> m AllSatResult
                 go !cnt !sofar
                   | Just maxModels <- allSatMaxModelCount cfg, cnt > maxModels
                   = do queryDebug ["*** Maximum model count request of " <> showText maxModels <> " reached, stopping the search."]
                        when (allSatPrintAlong cfg) $ io $ do
                          putStrLn "Search stopped since model count request was reached."
                          mapM_ putStrLn (allSatFunctionNotes sofar)
                        pure $! sofar { allSatMaxModelCountReached = True }
                   | True
                   = do queryDebug ["Looking for solution " <> showText cnt]

                        cs <- checkSat

                        let endMsg = finalize cnt cfg sofar

                        case cs of
                          Unsat  -> do endMsg Nothing
                                       pure sofar

                          Unk    -> do queryDebug ["*** Solver returned unknown, terminating query."]
                                       endMsg $ Just "[Solver returned unknown, terminating query.]"
                                       pure sofar{ allSatSolverReturnedUnknown = True }

                          DSat _ -> do queryDebug ["*** Solver returned delta-sat, terminating query."]
                                       endMsg $ Just "[Solver returned delta-sat, terminating query.]"
                                       pure sofar{ allSatSolverReturnedDSat = True }

                          Sat    -> do assocs <- mapM (\(sval, NamedSymVar sv n) -> do !cv <- getValueCV Nothing sv
                                                                                       pure (sv, (n, (sval, cv)))) vars

                                       let getUIFun ui@(nm, (isCurried, _, t)) = do
                                             v <- getUIFunInterpretation Nothing ui
                                             pure (nm, isCurried, t, v)
                                       functions <- mapM getUIFun allUiFuns

                                       uiRegVals <- mapM (\ui@(nm, _) -> (nm,) <$> getUICVal Nothing ui) allUiRegs

                                       obsvs <- getObservablesAtIndex Nothing

                                       bindings <- let grab i@(getSV -> sv) = case lookupInput fst sv assocs of
                                                                                Just (_, (_, (_, cv))) -> pure (i, cv)
                                                                                Nothing                -> do !cv <- getValueCV Nothing sv
                                                                                                             pure (i, cv)
                                                   in if validationRequested cfg
                                                         then Just <$> mapM grab allInputs
                                                         else pure Nothing

                                       uiBindings <- getUIBindings Nothing

                                       let values              = [(T.unpack n, cv) | (_, (n, (_, cv))) <- F.toList assocs]
                                           (inps, consts, obs) = modelValues values (first unBar <$> uiRegVals) (first T.unpack <$> sortOn fst obsvs)

                                           model = SMTModel { modelObjectives = []
                                                            , modelBindings   = F.toList <$> bindings
                                                            , modelAssocs     = consts ++ obs ++ inps
                                                            , modelUIFuns     = [(unBar n, (c, t, first fst v)) | (n, c, t, v) <- functions]
                                                            , modelUIBindings = uiBindings
                                                            }
                                           m = Satisfiable cfg model

                                           inputs  = map (snd . snd) (F.toList assocs)
                                           changed = inputChanges hasUSorts uiRegVals inputs
                                           tracked = [(n, t, v) | (n, _, t, v) <- functions, n `elem` uiFunsToReject]

                                       when (allSatPrintAlong cfg) $ do
                                         io $ putStrLn $ "Solution #" ++ show cnt ++ ":"
                                         io $ putStrLn $ showModel cfg model

                                       let resultsSoFar = sofar { allSatResults = m : allSatResults sofar }

                                       if allSatMaxModelCount cfg == Just cnt
                                          then go (cnt+1) resultsSoFar
                                          else do blocked <- blockModel changed (functionChanges cfg cnt tracked)
                                                  if blocked
                                                     then go (cnt+1) resultsSoFar
                                                     else do finalize (cnt+1) cfg resultsSoFar Nothing
                                                             pure resultsSoFar

         -- Constants, variables and their fields can share an equivalence class.
         inputChanges :: Bool -> [(String, CV)] -> [(SVal, CV)] -> Maybe SBool
         inputChanges hasUSorts constants vars = case changes of
           []   -> Nothing
           ds   -> Just $ SBV $ foldr1 svOr ds
           where inputs = [(constant n (kindOf cv), cv) | (n, cv) <- constants] ++ vars
                 constant nm k = SVal k $ Right $ cache $ \st -> newExpr st k (SBVApp (Uninterpreted (T.pack nm)) [])

                 (uninterpreted, interpreted)
                   | hasUSorts = partition (isUninterpreted . kindOf . fst) (concatMap modelFields inputs)
                   | True      = ([], inputs)
                 changes = [modelConstraint True sv cv | (sv, cv) <- interpreted] ++ partitionChanges uninterpreted

         -- Return False when there is nothing left to distinguish.
         blockModel :: Maybe SBool -> Maybe (T.Text, [T.Text]) -> m Bool
         blockModel Nothing  Nothing          = pure False
         blockModel (Just d) Nothing          = constrain d >> pure True
         blockModel changed  (Just (f, defs)) = do
           mapM_ (send True) defs
           clause <- case changed of
                       Nothing -> pure f
                       Just d  -> do sv <- inNewContext (`sbvToSV` d)
                                     pure $ "(or " <> f <> " " <> showText sv <> ")"
           send True $ "(assert " <> clause <> ")"
           pure True

-- A function differs from its previous interpretation if there is an
-- input where the results differ. Since each test occurs positively in
-- a disjunction, fresh constants can witness the differences even in a
-- quantifier-free logic. They never become SBV inputs to the next round.
functionChanges :: SMTConfig -> Int -> [(String, SBVType, FunctionInterpretation)] -> Maybe (T.Text, [T.Text])
functionChanges _   _   []      = Nothing
functionChanges cfg cnt tracked = Just (name, mergeSExpr (concat defs ++ combined))
  where prefix = T.pack $ sbvHiddenName ("allSat." ++ show cnt)
        name   = prefix <> ".reject"
        header = "(define-fun " <> name <> " () Bool"
        (rejects, defs) = unzip $ zipWith difference [0::Int ..] tracked
        combined = case rejects of
                     []     -> []
                     [x]    -> [header <> " " <> x <> ")"]
                     (x:xs) -> [header, "        (or " <> x] ++ ["            " <> e | e <- xs] ++ ["        ))"]

        difference idx (nm, typ@(SBVType ts), value) = (reject, witnesses ++ def)
          where fun       = prefix <> ".fun." <> showText idx
                reject    = fun <> ".reject"
                params    = [fun <> ".arg." <> showText i | i <- [0 .. length ts - 2]]
                witnesses = ["(declare-fun " <> p <> " () " <> smtType t <> ")" | (p, t) <- zip params ts]
                def       = [ "(define-fun " <> reject <> " () Bool"
                            , "  (distinct (" <> T.pack nm <> " " <> T.unwords params <> ")"
                            ] ++ previous ++ ["  ))"]

                previous = case value of
                  Right (rows, deflt) -> map row rows ++ ["   " <> scv deflt <> T.replicate (length rows) ")"]
                  Left (display, raw)
                    | Just body <- lambdaAt nm params raw -> ["   " <> body]
                    | True -> error $ unlines [ ""
                                              , "*** Data.SBV.allSat: Cannot block the following function model:"
                                              , "***     " ++ nm ++ " :: " ++ show typ
                                              , "***     " ++ display
                                              , "*** Expected a table or a supported closed SMT-LIB lambda."
                                              , "*** Use isNonModelVar to ignore this function or allSatTrackUFs = False to ignore all functions."
                                              ]

                scv         = cvToSMTLibWith (solverRoundingMode cfg)
                row (as, r) = "   (ite (and " <> T.unwords (zipWith eq params as) <> ") " <> scv r
                eq p a      = "(= " <> p <> " " <> scv a <> ")"

-- Evaluate a solver lambda at the fresh witnesses. A reference to a
-- model-local constant or another function could change in the next
-- model. Only reuse terms built from bound variables, exact literals and
-- total operations. A simultaneous let avoids textual substitution.
lambdaAt :: String -> [T.Text] -> String -> Maybe T.Text
lambdaAt nm params reply
  | Just (App [App [Atom actual, App [Atom "lambda", App args, body]]]) <- parseSMTTerm reply
  , unBar actual == unBar nm
  , Just names <- traverse binder args
  , length names == length params
  , closed (map unBar names) body
  = let bind n p = App [Atom n, Atom (T.unpack p)]
    in Just $ T.pack $ renderSMTTerm $ App [Atom "let", App (zipWith bind names params), body]
  | True
  = Nothing
  where binder (App [Atom n, _]) = Just n
        binder _                 = Nothing

        closed vars (Atom a) = unBar a `elem` vars || literalAtom a
        closed vars (App [Atom "let", App bindings, body])
          | Just ns <- traverse binder bindings
          = all (closedBinding vars) bindings && closed (map unBar ns ++ vars) body
        closed _ (App [Atom "_", Atom ('b':'v':v), Atom w]) = digits v && digits w
        closed vars (App (Atom op:args)) = op `elem` operators && all (closed vars) args
        closed vars (App (App (Atom "_":Atom op:indices):args))
          = op `elem` indexed && all index indices && all (closed vars) args
        closed _ (App _) = False

        closedBinding vars (App [_, rhs]) = closed vars rhs
        closedBinding _    _              = False
        index (Atom n) = digits n
        index (App _)  = False

        literalAtom ('#':'b':bs) = not (null bs) && all (`elem` ("01" :: String)) bs
        literalAtom ('#':'x':xs) = not (null xs) && all isHexDigit xs
        literalAtom ('"':_)      = True
        literalAtom a            = a == "true" || a == "false" || digits a
        digits s                 = not (null s) && all isDigit s

        operators = concatMap words
          [ "not => and or xor = distinct ite + - * abs <= < >= >"
          , "concat bvnot bvneg bvand bvor bvxor bvnand bvnor bvxnor bvcomp"
          , "bvadd bvsub bvmul bvudiv bvsdiv bvurem bvsrem bvsmod bvshl bvlshr bvashr"
          , "bvult bvule bvugt bvuge bvslt bvsle bvsgt bvsge"
          , "str.++ str.len str.< str.<= str.at str.substr str.contains str.prefixof str.suffixof"
          ]
        indexed = words "extract repeat zero_extend sign_extend rotate_left rotate_right"

-- | Generalization of 'Data.SBV.Control.getUnsatAssumptions'
getUnsatAssumptions :: (MonadIO m, MonadQuery m) => [String] -> [(String, a)] -> m [a]
getUnsatAssumptions originals proxyMap = do
        let cmd = "(get-unsat-assumptions)" :: T.Text

            bad = unexpected "getUnsatAssumptions" cmd "a list of unsatisfiable assumptions"
                           $ Just [ "Make sure you use:"
                                  , ""
                                  , "       setOption $ ProduceUnsatAssumptions True"
                                  , ""
                                  , "to make sure the solver is ready for producing unsat assumptions,"
                                  , "and that there is a model by first issuing a 'checkSat' call."
                                  ]

        r <- ask cmd

        -- If unsat-cores are enabled, z3 might end-up printing an assumption that wasn't
        -- in the original list of assumptions for `check-sat-assuming`. So, we walk over
        -- and ignore those that weren't in the original list, and put a warning for those
        -- we couldn't find.
        let walk []     sofar = pure $ reverse sofar
            walk (a:as) sofar = case a `lookup` proxyMap of
                                  Just v  -> walk as (v:sofar)
                                  Nothing -> do queryDebug [ "*** In call to 'getUnsatAssumptions'"
                                                           , "***"
                                                           , "***    Unexpected assumption named: " <> showText a
                                                           , "***    Was expecting one of       : " <> showText originals
                                                           , "***"
                                                           , "*** This can happen if unsat-cores are also enabled. Ignoring."
                                                           ]
                                                walk as sofar

        case parseSymbolList r of
          Just xs -> walk xs []
          Nothing -> bad r Nothing

-- | Timeout a query action, typically a command call to the underlying SMT solver.
-- The duration is in microseconds (@1\/10^6@ seconds). If the duration
-- is negative, then no timeout is imposed. When specifying long timeouts, be careful not to exceed
-- @maxBound :: Int@. (On a 64 bit machine, this bound is practically infinite. But on a 32 bit
-- machine, it corresponds to about 36 minutes!)
--
-- Semantics: The call @timeout n q@ causes the timeout value to be applied to all interactive calls that take place
-- as we execute the query @q@. That is, each call that happens during the execution of @q@ gets a separate
-- time-out value, as opposed to one timeout value that limits the whole query. This is typically the intended behavior.
-- It is advisable to apply this combinator to calls that involve a single call to the solver for
-- finer control, as opposed to an entire set of interactions. However, different use cases might call for different scenarios.
--
-- Calls can be nested: The innermost value applies while the inner query runs, and the outer value is back in effect afterwards.
--
-- NB. The previous value is put back only if the query completes. If it raises an exception, and that exception is caught
-- so that the enclosing query continues, then the inner value stays in effect: We cannot intercept exceptions in an
-- arbitrary monad. The version specialized to 'IO', 'Data.SBV.Control.timeout', does not have this limitation.
--
-- If the solver responds within the time-out specified, then we continue as usual. However, if the backend solver times-out
-- using this mechanism, there is no telling what the state of the solver will be. Thus, we raise an error in this case.
timeout :: (MonadIO m, MonadQuery m) => Int -> m a -> m a
timeout n q = do QueryState{queryTimeOutValue = prev} <- getQueryState
                 modifyQueryState (\qs -> qs {queryTimeOutValue = Just n})
                 r <- q
                 -- Restore what was in effect before: We might be running inside another call to timeout.
                 modifyQueryState (\qs -> qs {queryTimeOutValue = prev})
                 pure r

-- | Read the value of a single named term, checking the echoed name.
parseBinding :: Monad m => String -> String -> (String -> Maybe [String] -> m SExpr) -> m SExpr
parseBinding nm r bad = either (\err -> bad r (Just [err])) pure (parseSExprBinding nm r)

-- | Bail out if a parse goes bad
parse :: String -> (String -> Maybe [String] -> a) -> (SExpr -> a) -> a
parse r fCont sCont = case parseSExpr r of
                        Left  e   -> fCont r (Just [e])
                        Right res -> sCont res

-- | Generalization of 'Data.SBV.Control.unexpected'
unexpected :: (MonadIO m, MonadQuery m) => String -> T.Text -> String -> Maybe [String] -> String -> Maybe [String] -> m a
unexpected ctx sent expected mbHint received mbReason = do
        -- empty the response channel first
        extras <- retrieveResponse "terminating upon unexpected response" (Just 5000000)

        cfg <- getConfig

        let exc = SBVException { sbvExceptionDescription = "Unexpected response from the solver, context: " ++ ctx
                               , sbvExceptionSent        = Just (T.unpack sent)
                               , sbvExceptionExpected    = Just expected
                               , sbvExceptionReceived    = Just received
                               , sbvExceptionStdOut      = Just $ unlines extras
                               , sbvExceptionStdErr      = Nothing
                               , sbvExceptionExitCode    = Nothing
                               , sbvExceptionConfig      = cfg
                               , sbvExceptionReason      = mbReason
                               , sbvExceptionHint        = mbHint
                               }

        io $ C.throwIO exc

-- | Convert a query result to an SMT Problem
runProofOn :: SBVRunMode -> QueryContext -> [String] -> Result -> SMTProblem
runProofOn rm context comments res@(Result progInfo ki _qcInfo _observables _codeSegs is consts tbls uis defns pgm cstrs _assertions outputs) =
     let (config, isSat, isSafe, isSetup) = case rm of
                                              SMTMode _ stage s c -> (c, s, isSafetyCheckingIStage stage, isSetupIStage stage)
                                              _                   -> error $ "runProofOn: Unexpected run mode: " ++ show rm

         o | isSafe = trueSV
           | True   = case outputs of
                        []  | isSetup -> trueSV
                        [so]          -> case so of
                                           SV KBool _ -> so
                                           _          -> error $ unlines [ "Impossible happened, non-boolean output: " ++ show so
                                                                         , "Detected while generating the trace:\n" ++ show res
                                                                         ]
                        os  -> error $ unlines [ "User error: Multiple output values detected: " ++ show os
                                               , "Detected while generating the trace:\n" ++ show res
                                               , "*** Check calls to \"output\", they are typically not needed!"
                                               ]

     in checkSMTKinds config progInfo ki `seq`
        SMTProblem { smtLibPgm = toSMTLib config context progInfo ki isSat comments is consts tbls uis defns pgm cstrs o }

-- | Generalization of 'Data.SBV.Control.executeQuery'
executeQuery :: forall m a. ExtractIO m => QueryContext -> QueryT m a -> SymbolicT m a
executeQuery queryContext originalQuery = do
     st <- symbolicEnv
     rm <- liftIO $ readIORef (runMode st)

     -- Make sure the phases match:
     () <- liftIO $ case (queryContext, rm) of
                      (QuerySingleCheck, SMTMode QuerySingleCheck ISetup _ _) -> pure ()
                      (QueryInternal, _)                                      -> pure ()
                      (QueryExternal, SMTMode QueryExternal ISetup _ _)       -> pure ()
                      _                                                       -> invalidQuery rm

     case rm of
        -- Transitioning from setup
        SMTMode qc stage isSAT cfg | not (isRunIStage stage) -> do

                  let slvr    = solver cfg
                      backend = engine slvr

                  -- make sure if we have dsat precision, then solver supports it
                  let dsatOK =  isNothing (dsatPrecision cfg)
                             || isJust    (supportsDeltaSat (capabilities slvr))

                  unless dsatOK $ error $ unlines
                                     [ ""
                                     , "*** Data.SBV: Delta-sat precision is specified."
                                     , "***           But the chosen solver (" ++ show (name slvr) ++ ") does not support"
                                     , "***           delta-satisfiability."
                                     ]

                  res     <- liftIO $ extractSymbolicSimulationState st
                  setOpts <- liftIO $ reverse <$> readIORef (rSMTOptions st)

                  -- If there are values that might be infinite, we must make sure the constraints rule those cases out,
                  -- regardless of the goal: If we were to take the goal into account, the claim that a possibly infinite
                  -- list has non-negative length would go thru, even though it diverges in Haskell. So, in this case, we hold
                  -- the goal back, do the check right after the solver has the rest of the program, and only then assert
                  -- the goal. See 'checkInfiniteCases'.
                  infiniteCases <- liftIO $ readIORef (rInfiniteCases st)

                  let (res', heldGoal)
                        | null infiniteCases || isSafetyCheckingIStage stage = (res, Nothing)
                        | True = case resOutputs res of
                                   [so@(SV KBool _)] -> let (vacuous, absurd, neutral, asrt)
                                                              | isSAT = (trueSV,  falseSV, trueSV,  showText so)
                                                              | True  = (falseSV, trueSV,  falseSV, "(not " <> showText so <> ")")
                                                            goal | so == vacuous = Nothing
                                                                 | so == absurd  = Just "false"
                                                                 | True          = Just asrt
                                                        in (res{resOutputs = [neutral]}, goal)
                                   _                 -> (res, Nothing)

                  -- Force the kind checks before checking termination of the definitions.
                  let !(SMTProblem{smtLibPgm}) = runProofOn rm queryContext [] res'
                      cfg' = cfg { solverSetOptions = solverSetOptions cfg ++ setOpts }
                      pgm  = smtLibPgm cfg'

                  checks <- liftIO $ readIORef (rMeasureChecks st)
                  liftIO $ verifyMeasureChecks cfg st checks

                  liftIO $ writeIORef (runMode st) $ SMTMode qc IRun isSAT cfg

                  let terminateSolver maybeForwardedException = do
                         qs <- readIORef $ rQueryState st
                         case qs of
                           Nothing                         -> pure ()
                           Just QueryState{queryTerminate} -> queryTerminate maybeForwardedException

                  -- Ordinary checkSat uses the default lexicographic priority.
                  -- getOptimizeResult changes it only for the duration of a search.
                  let restQuery = case queryContext of
                                    QuerySingleCheck -> originalQuery
                                    QueryInternal    -> originalQuery
                                    QueryExternal    -> do getObjectives >>= registerObjectives
                                                           originalQuery

                      userQuery = do unless (null infiniteCases) $ do
                                        checkInfiniteCases
                                        F.for_ heldGoal $ \g -> send True $ "(assert " <> g <> ")"
                                     restQuery

                  lift $ join $ liftIO $ C.mask $ \restore -> do
                    r <- restore (extractIO $ join $ liftIO $ backend cfg' st (smtLibPgmText pgm) $ extractIO . runReaderT (runQueryT userQuery))
                          `C.catch` \e -> terminateSolver (Just e) >> C.throwIO (e :: C.SomeException)
                    terminateSolver Nothing
                    pure r

        -- Already in a query, in theory we can just continue, but that causes use-case issues
        -- so we reject it. TODO: Review if we should actually support this. The issue arises with
        -- expressions like this:
        --
        -- In the following t0's output doesn't get recorded, as the output call is too late when we get
        -- here. (The output field isn't "incremental.") So, t0/t1 behave differently!
        --
        --   t0 = satWith z3{verbose=True, transcript=Just "t.smt2"} $ query (return (false::SBool))
        --   t1 = satWith z3{verbose=True, transcript=Just "t.smt2"} $ ((return (false::SBool)) :: Predicate)
        --
        -- Also, not at all clear what it means to go in an out of query mode:
        --
        -- r = runSMTWith z3{verbose=True} $ do
        --         a' <- sInteger "a"
        --
        --        (a, av) <- query $ do _ <- checkSat
        --                              av <- getValue a'
        --                              return (a', av)
        --
        --        liftIO $ putStrLn $ "Got: " ++ show av
        --        -- constrain $ a .> literal av + 1      -- Can't do this since we're "out" of query. Sigh.
        --
        --        bv <- query $ do constrain $ a .> literal av + 1
        --                         _ <- checkSat
        --                         getValue a
        --
        --        return $ a' .== a' + 1
        --
        -- This would be one possible implementation, alas it has the problems above:
        --
        --    SMTMode IRun _ _ -> liftIO $ evalStateT userQuery st
        --
        -- So, we just reject it.

        SMTMode _ IRun _ _ -> error $ unlines [ ""
                                              , "*** Data.SBV: Unsupported nested query is detected."
                                              , "***"
                                              , "*** Please group your queries into one block. Note that this"
                                              , "*** can also arise if you have a call to 'query' not within 'runSMT'"
                                              , "*** For instance, within 'sat'/'prove' calls with custom user queries."
                                              , "*** The solution is to do the sat/prove part in the query directly."
                                              , "***"
                                              , "*** While multiple/nested queries should not be necessary in general,"
                                              , "*** please do get in touch if your use case does require such a feature,"
                                              , "*** to see how we can accommodate such scenarios."
                                              ]

        -- Otherwise choke!
        _ -> invalidQuery rm

  where invalidQuery rm = error $ unlines [ ""
                                          , "*** Data.SBV: Invalid query call."
                                          , "***"
                                          , "***   Current mode: " ++ show rm
                                          , "***"
                                          , "*** Query calls are only valid within runSMT/runSMTWith calls,"
                                          , "*** and each call to runSMT should have only one query call inside."
                                          ]

-- | Register the objective trackers and goals at setup and after reset-assertions.
registerObjectives :: (MonadIO m, MonadQuery m) => [Objective (SV, SV)] -> m ()
registerObjectives objectives =
  unless (null objectives) $ do
    config <- getConfig
    unless (supportsOptimization (capabilities (solver config))) $
      error $ unlines [ ""
                      , "*** Data.SBV: The backend solver " ++ show (name (solver config)) ++ " does not support optimization goals."
                      , "*** Please use a solver that has support, such as z3"
                      ]

    when (validateModel config && not (optimizeValidateConstraints config)) $
           error $ unlines [ ""
                           , "*** Data.SBV: Model validation is not supported in optimization calls."
                           , "***"
                           , "*** Instead, use `cfg{optimizeValidateConstraints = True}`"
                           , "***"
                           , "*** which checks that the results satisfy the constraints but does"
                           , "*** NOT ensure that they are optimal."
                           ]

    -- Z3 returns group IDs alongside numeric objective trackers. Give each
    -- group a private symbol so user text cannot change a command or collide
    -- with a tracker. Keep the same IDs for independent models and resets.
    let (_, registered) = mapAccumL nameGroup Map.empty objectives
    mapM_ (send True . T.pack) (concatMap minmax registered)
    modifyQueryState $ \qs -> qs{queryObjectives = registered}
  where nameGroup groups (AssertWithPenalty nm xy (Penalty w (Just g))) =
          let key = unBar g  -- A and |A| have always named the same group.
              gid = Map.findWithDefault (sbvName ("soft." ++ show (Map.size groups))) key groups
          in (Map.insert key gid groups, AssertWithPenalty nm xy (Penalty w (Just gid)))
        nameGroup groups obj                                            = (groups, obj)

        mkEq (x, y) = "(assert (= " ++ show x ++ " " ++ show y ++ "))"

        minmax (Minimize          _  xy@(_, v))     = [mkEq xy, "(minimize "    ++ show v                 ++ ")"]
        minmax (Maximize          _  xy@(_, v))     = [mkEq xy, "(maximize "    ++ show v                 ++ ")"]
        minmax (AssertWithPenalty nm xy@(_, v) mbp) = [mkEq xy, "(assert-soft " ++ show v ++ penalize mbp ++ ")"]
          where penalize DefaultPenalty    = ""
                penalize (Penalty w mbGrp)
                   | w <= 0 = error $ unlines [ "SBV.AssertWithPenalty: Goal " ++ show nm ++ " is assigned a non-positive penalty: " ++ shw
                                              , "All soft goals must have > 0 penalties associated."
                                              ]
                   | True   = " :weight " ++ shw ++ maybe "" group mbGrp
                   where shw = show (fromRational w :: Double)

                group gid = " :id " ++ gid

-- | Just after a check-sat is issued, collect objective values. Used
-- internally only, not exposed to the user.
getObjectiveValues :: (MonadIO m, MonadQuery m) => m [(String, GeneralizedCV)]
getObjectiveValues = mapMaybe snd <$> getObjectiveInfo

-- | Keep each tracker with its value in solver order. Soft groups have a
-- model index but no tracker value. The default group also has no name.
getObjectiveInfo :: forall m. (MonadIO m, MonadQuery m) => m [(Maybe String, Maybe (String, GeneralizedCV))]
getObjectiveInfo = do
  let cmd = "(get-objectives)" :: T.Text
      bad = unexpected "getObjectiveValues" cmd "a list of objective values" Nothing

  r <- ask cmd
  si <- queryState >>= getSInfo
  inputs <- F.toList <$> getTopLevelInputs
  parse r bad $ \case
    EApp (ECon "objectives" : es) -> mapM (getObjValue si (bad r) inputs) es
    _                             -> bad r Nothing

  where -- | Parse an objective value out.
        getObjValue :: SInfo -> (forall a. Maybe [String] -> m a) -> [NamedSymVar] -> SExpr -> m (Maybe String, Maybe (String, GeneralizedCV))
        getObjValue si bailOut inputs expr =
                case expr of
                  EApp [_]          -> pure (Nothing, Nothing)
                  EApp [ECon nm, v] -> (Just (unBar nm),) <$> locate nm v
                  _                 -> dontUnderstand (show expr)

          where locate nm v = case listToMaybe [p | p@(NamedSymVar sv _) <- inputs, show sv == nm] of
                                Nothing                          -> pure Nothing -- Happens when the soft assertion has a group-id that's not one of the input names
                                Just (NamedSymVar sv actualName) -> grab sv v >>= \val -> pure $ Just (T.unpack actualName, val)

                dontUnderstand s = bailOut $ Just [ "Unable to understand solver output."
                                                  , "While trying to process: " ++ s
                                                  ]

                grab :: SV -> SExpr -> m GeneralizedCV
                grab s topExpr
                  | Just v <- recoverKindedValue si k topExpr = pure $ RegularCV v
                  | True                                      = ExtendedCV <$> cvt (simplify topExpr)
                  where k = kindOf s

                        -- Convert to an extended expression. Hopefully complete!
                        cvt :: SExpr -> m ExtCV
                        cvt (ECon "oo")                    = pure $ Infinite  k
                        cvt (ECon "epsilon")               = pure $ Epsilon   k
                        cvt (EApp [ECon "interval", x, y]) =          Interval  <$> cvt x <*> cvt y
                        cvt (ENum    (i, _, _))            = pure $ BoundedCV $ mkConstCV k i
                        cvt (EReal   r)                    = pure $ BoundedCV $ CV k $ CAlgReal r
                        cvt (EFloat  f)                    = pure $ BoundedCV $ CV k $ CFloat   f
                        cvt (EDouble d)                    = pure $ BoundedCV $ CV k $ CDouble  d
                        cvt (EApp [ECon "+", x, y])        =          AddExtCV <$> cvt x <*> cvt y
                        cvt (EApp [ECon "*", x, y])        =          MulExtCV <$> cvt x <*> cvt y
                        -- Nothing else should show up, hopefully!
                        cvt e = dontUnderstand (show e)

                        -- drop the pesky to_real's that Z3 produces.. Cool but useless.
                        simplify :: SExpr -> SExpr
                        simplify (EApp [ECon "to_real", n]) = n
                        simplify (EApp xs)                  = EApp (map simplify xs)
                        simplify e                          = e

-- | Generalization of 'Data.SBV.Control.getModel'
getModel :: (MonadIO m, MonadQuery m) => m SMTModel
getModel = requireModel "getModel" >> getModelAtIndex Nothing

-- Request up to 64 scalar inputs in one round trip. Keep small groups on
-- the single-value path, as well as indexed models and queries with explicit
-- per-command timeouts. The solvers below return bindings in request order.
getModelInputs :: (MonadIO m, MonadQuery m) => Maybe Int -> UserInputs -> m (S.Seq (NamedSymVar, CV))
getModelInputs mbi inputs = do
  QueryState{queryConfig, queryTimeOutValue} <- getQueryState
  if isNothing mbi && isNothing queryTimeOutValue && batched (name (solver queryConfig))
     then join <$> mapM readGroup (S.chunksOf 64 inputs)
     else mapM single inputs
  where single i = (i,) <$> getValueCV mbi (getSV i)

        batched Z3        = True
        batched CVC5      = True
        batched ABC       = False
        batched Boolector = False
        batched Bitwuzla  = False
        batched DReal     = False
        batched MathSAT   = False
        batched Yices     = False
        batched OpenSMT   = False

        scalar (getSV -> s) = isBoolean s || isBounded s || isUnbounded s

        readGroup group
          | S.length group < 8 || not (all scalar group) = mapM single group
          | True = do
            let named = [(i, show (getSV i)) | i <- F.toList group]
                cmd   = "(get-value (" <> T.unwords (map (T.pack . snd) named) <> "))"
                bad   = unexpected "get-value" cmd "one binding per input in request order" Nothing
            r  <- ask cmd
            si <- queryState >>= getSInfo
            let decode (i, nm) (EApp [ECon v, val])
                  | unBar v == nm = (i,) <$> recoverKindedValue si (kindOf (getSV i)) val
                decode _ _        = Nothing
            parse r bad $ \case
              EApp pairs | length pairs == length named
                         , Just values <- zipWithM decode named pairs -> pure (S.fromList values)
              _ -> bad r Nothing

-- | Get a model stored at an index. This is likely very Z3 specific!
getModelAtIndex :: (MonadIO m, MonadQuery m) => Maybe Int -> m SMTModel
getModelAtIndex mbi = do
    State{runMode} <- queryState
    rm <- io $ readIORef runMode
    case rm of
      m@CodeGen     -> error $ "SBV.getModel: Model is not available in mode: " ++ show m
      m@LambdaGen{} -> error $ "SBV.getModel: Model is not available in mode: " ++ show m
      m@Concrete{}  -> error $ "SBV.getModel: Model is not available in mode: " ++ show m
      SMTMode{}     -> do
          cfg <- getConfig
          uis <- getUIs

          allModelInputs <- getTopLevelInputs
          obsvs          <- getObservablesAtIndex mbi

          inputAssocs <- getModelInputs mbi allModelInputs

          -- Validation needs every input in its original order. Reuse the
          -- pairs we just read before filtering and sorting for display.
          let prepare  = S.unstableSort . S.filter (not . mustIgnoreVar cfg . getUserName . fst)
              assocs   = first getUserName <$> prepare inputAssocs
              bindings = if validationRequested cfg then Just (F.toList inputAssocs) else Nothing

          -- collect UIs, and UI functions if requested
          let uiFuns = [ui | ui@(nm, (_, _, SBVType as)) <- uis, length as >  1, allSatTrackUFs cfg, not (mustIgnoreVar cfg (T.pack nm))] -- functions have at least two things in their type!
              uiRegs = [ui | ui@(nm, (_, _, SBVType as)) <- uis, length as == 1,                     not (mustIgnoreVar cfg (T.pack nm))]

          -- If there are uninterpreted functions, arrange so that z3's pretty-printer flattens things out
          -- as cex's tend to get larger
          unless (null uiFuns) $
             let solverCaps = capabilities (solver cfg)
             in F.for_ (supportsFlattenedModels solverCaps) (mapM_ (send True . T.pack))

          uiFunVals <- mapM (\ui@(nm, (c, _, t)) -> (\a -> (nm, (c, t, a))) <$> getUIFunCVAssoc mbi ui) uiFuns

          uiVals    <- mapM (\ui@(nm, (_, _, _)) -> (nm,) <$> getUICVal mbi ui) uiRegs

          uiBindings <- getUIBindings mbi

          let unpack              = first (unBar . T.unpack)
              (inps, consts, obs) = modelValues (unpack <$> F.toList assocs) (first unBar <$> uiVals) (unpack <$> sortOn fst obsvs)

          pure $ unBarModel $ SMTModel { modelObjectives = []
                                       , modelBindings   = bindings
                                       , modelAssocs     = consts ++ inps ++ obs
                                       , modelUIFuns     = uiFunVals
                                       , modelUIBindings = uiBindings
                                       }

-- | Collect the values of all uninterpreted constants and functions, so they can be used during model validation.
-- Note that we collect all of them here, ignoring 'allSatTrackUFs' and 'isNonModelVar'; as validation needs them all.
-- Constants are represented as functions with no arguments: The table is empty, and the value is the default.
getUIBindings :: (MonadIO m, MonadQuery m) => Maybe Int -> m (Maybe [(String, Either String ([([CV], CV)], CV))])
getUIBindings mbi = do
   cfg <- getConfig
   if not (validationRequested cfg)
      then pure Nothing
      else do uis <- getUIs
              let get ui@(nm, (_, _, SBVType as))
                    | length as == 1 = (\cv -> (nm, Right ([], cv))) <$> getUICVal mbi ui
                    | True           = (nm,) <$> getUIFunCVAssoc mbi ui
              Just <$> mapM get uis

-- | Remove the bars from model names; these are (mostly!) automatically inserted
unBarModel :: SMTModel -> SMTModel
unBarModel SMTModel {modelObjectives, modelBindings, modelAssocs, modelUIFuns, modelUIBindings}
   = SMTModel { modelObjectives = ubf       <$> modelObjectives
              , modelBindings   = (ubn <$>) <$> modelBindings
              , modelAssocs     = modelAssocs  -- Already unquoted before resolving name collisions.
              , modelUIFuns     = ubf       <$> modelUIFuns
              , modelUIBindings = (ubf <$>) <$> modelUIBindings
              }
   where ubf (n, a) = (unBar n, a)
         ubn (NamedSymVar sv nm, a) = (NamedSymVar sv (unBarT nm), a)

         unBarT t = case T.uncons t of
                      Just ('|', rest) | not (T.null rest) && T.last rest == '|' -> T.init rest
                      _                                                          -> t

{- HLint ignore module          "Reduce duplication" -}
{- HLint ignore getAllSatResult "Use forM_"          -}
{- HLint ignore getModelAtIndex "Use forM_"          -}
