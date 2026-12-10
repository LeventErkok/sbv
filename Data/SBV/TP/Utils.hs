-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.TP.Utils
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Various theorem-proving machinery.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds                  #-}
{-# LANGUAGE DeriveAnyClass             #-}
{-# LANGUAGE DeriveGeneric              #-}
{-# LANGUAGE DerivingStrategies         #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE NamedFieldPuns             #-}
{-# LANGUAGE ScopedTypeVariables        #-}
{-# LANGUAGE TupleSections              #-}
{-# LANGUAGE TypeAbstractions           #-}
{-# LANGUAGE TypeApplications           #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.TP.Utils (
         TP, runTP, runTPWith, tryTP, whenDryRun, unlessDryRun, Proof(..), ProofObj(..), assumptionFromProof, sorry, quickCheckProof, uncheckedProofs, noTermCheckProof
       , startTP, finishTP, getTPState, getTPConfig, setTPConfig, tpGetNextUnique, rejectDryRunProofs, TPState(..), TPStats(..), RootOfTrust(..)
       , TPProofContext(..), message, updStats, rootOfTrust, concludeModulo, printLemmaResult
       , ProofTree(..), TPUnique(..), showProofTree, showProofTreeHTML
       , addToProofCache, lookupProofCache, returnCachedProof, checkDefinitions
       , tpQuiet, tpAsms, tpStats
       , measureLemma, measureLemmaWith
       ) where

import Control.Exception    (Exception, try)
import Control.Monad        (unless, when)
import Control.Monad.Reader (ReaderT(..), runReaderT, MonadReader, ask, liftIO)
import Control.Monad.Trans  (MonadIO)

import Data.Generics (everywhere, mkT)

import Data.Time (NominalDiffTime)

import Data.Tree
import Data.Tree.View

import Data.Proxy
import Data.Typeable (typeOf, TypeRep)

import Data.Char (isSpace)
import Data.List  (intercalate, isPrefixOf, isSuffixOf, isInfixOf, nub, sort, dropWhileEnd, partition, stripPrefix)
import Data.Maybe (isJust, mapMaybe)
import Data.Int  (Int64)
import Data.Text (Text)

import Data.SBV.Utils.Lib (unQuote, barify)

import System.IO     (hFlush, stdout)
import System.Random (randomIO)

import Data.SBV.Core.Data      (SBool, sTrue, Forall(..), QuantifiedBool, quantifiedBool, SBV(..), SV(..), NodeId(..), SBVExpr(..), SBVPgm(..), Op(..), CV(..), Kind, kindOf)
import Data.SBV.Core.Model     (label, MeasureHelper(..))
import Data.SBV.Core.Symbolic  (SMTConfig, TPOptions(..), State(..), mkNewState, svToSV, SBVRunMode(..), globalSBVContext, SMTDef(SMTDef), smtDefEq, conflictError, uncheckedFunctions)
import Data.SBV.Provers.Prover (defaultSMTCfg, SMTConfig(..))

import Data.SBV.Utils.TDiff (showTDiff, timeIf)
import Control.DeepSeq (NFData(rnf))

import Data.Foldable (toList)
import Data.IORef

import GHC.Generics
import Data.Dynamic

import qualified Data.Map.Strict as Map

import qualified Data.Set as Set
import Data.Set (Set)

-- | Various statistics we collect
data TPStats = TPStats { noOfCheckSats :: !Int
                       , solverElapsed :: !NominalDiffTime
                       , qcElapsed     :: !NominalDiffTime
                       }

-- | Extra state we carry in a TP context
data TPState = TPState { stats               :: IORef TPStats
                       , proofCache          :: IORef (Map.Map (PropFingerprint, TypeRep) [ProofObj])
                       , config              :: IORef SMTConfig
                       , inRecallContext     :: IORef Int
                       , measuresVerified    :: IORef (Set String)
                       , productiveVerified  :: IORef (Set String)
                       , infiniteFunctions   :: IORef (Set String)               -- ^ Productive functions used in this run that are certainly infinite
                       , measuresEncountered :: IORef (Set String)
                       , definitions         :: IORef (Map.Map String DefRecord) -- ^ Every function definition seen in this run, by name
                       , dryRun              :: IORef Bool    -- ^ If True, collecting ribbon widths (no proving)
                       , maxRibbon           :: IORef Int     -- ^ Session-wide maximum ribbon length
                       }

-- | Monad for running TP proofs in.
newtype TP a = TP (ReaderT TPState IO a)
            deriving newtype (Applicative, Functor, Monad, MonadIO, MonadReader TPState, MonadFail)

-- | Run a TP action, catching exceptions.
tryTP :: Exception e => TP a -> TP (Either e a)
tryTP (TP act) = TP $ ReaderT $ \st -> try (runReaderT act st)

-- | Run an action only during the dry-run pass.
whenDryRun :: TP () -> TP ()
whenDryRun act = do st <- ask
                    isDry <- liftIO $ readIORef (dryRun st)
                    when isDry act

-- | Run an action only during the real (non-dry-run) pass. Useful for guarding user-facing output
-- (e.g., proof tree printing) that should be suppressed during ribbon calculation.
unlessDryRun :: TP () -> TP ()
unlessDryRun act = do st <- ask
                      isDry <- liftIO $ readIORef (dryRun st)
                      unless isDry act

-- | Extract the integer node ID from an SV.
svIntId :: SV -> Int
svIntId (SV _ (NodeId (_, _, i))) = i

-- | Zero out the SBVContext in an SV, keeping only the kind and integer node ID.
-- Used to normalize 'Op' values for fingerprinting.
zeroSV :: SV -> SV
zeroSV (SV k (NodeId (_, mb, i))) = SV k (NodeId (globalSBVContext, mb, i))

-- | Zero out all embedded SBVContext values inside an 'Op' using SYB generic traversal.
-- This automatically handles all current and future Op constructors that embed SV's.
zeroContextInOp :: Op -> Op
zeroContextInOp = everywhere (mkT zeroSV)

-- | Fingerprint of a proposition's symbolic expression DAG.
-- Computed by evaluating 'quantifiedBool' in a fresh State and extracting
-- the expression program (with embedded SV contexts zeroed out via SYB),
-- the constant map (mapping constant values to their SV int IDs), the final result SV, and
-- the definitions of all the functions the proposition refers to, directly or indirectly.
-- Two identical propositions evaluated in identically-initialized States produce
-- identical fingerprints. Different propositions diverge somewhere in variable creation,
-- expression construction, or hash-consing, producing different fingerprints.
--
-- The definitions are essential for soundness: The expression program records a call to a
-- function created by 'Data.SBV.smtFunction' by the name of the function only. Without the
-- definitions, a proposition would be confused with one that calls a different function that
-- happens to have the same name.
--
-- So are the kinds: Each node is recorded with its kind, and each uninterpreted name with its type.
-- Otherwise a proposition about, say, an uninterpreted integer would be confused with the same
-- proposition about an uninterpreted word of the same name; and what holds for one need not hold for the other.
newtype PropFingerprint = PropFingerprint ([(CV, Int)], [(Int, Kind, Op, [Int])], Int, [DefFingerprint], [(String, String)])
  deriving (Eq, Ord)

-- | Fingerprint of a function definition: Its name, result kind, the definitions it refers to, parameters, and body.
type DefFingerprint = (String, String, [String], Maybe Text, Text)

-- | Fingerprint a definition. This looks at the same parts of the definition as 'smtDefEq' does.
defFingerprint :: String -> SMTDef -> DefFingerprint
defFingerprint nm (SMTDef k refs params body) = (nm, show k, refs, params, body 0)

-- | Compute the fingerprint of a proposition by evaluating it in a fresh
-- lightweight State (no solver connection needed). The State is created via
-- 'mkNewState' with 'LambdaGen' mode, which initializes all counters identically
-- without starting a solver process.
propFingerprint :: QuantifiedBool a => a -> IO PropFingerprint
propFingerprint prop = do
  st  <- mkNewState defaultSMTCfg (LambdaGen Nothing)
  sv  <- svToSV st (unSBV (quantifiedBool prop))
  pgm <- readIORef (spgm st)
  cm  <- readIORef (rconstMap st)
  ds  <- readIORef (rDefns st)
  uis <- readIORef (rUIMap st)
  let entries = [ (svIntId target, kindOf target, zeroContextInOp op, map svIntId args)
                | (target, SBVApp op args) <- toList (pgmAssignments pgm)
                ]
      consts  = [(c, svIntId s) | (c, s) <- Map.toAscList cm]
      defs    = [defFingerprint nm d | (nm, (d, _)) <- Map.toAscList ds]
      unints  = [(nm, show t) | (nm, (_, _, t)) <- Map.toAscList uis]
  pure $ PropFingerprint (consts, entries, svIntId sv, defs, unints)

-- | Make sure the functions defined in a proof session agree with those of the same name we have
-- seen in the earlier sessions of this run, and record the new ones. SBV identifies a function
-- created by 'Data.SBV.smtFunction' by its name, and it already rejects two differing definitions that
-- share a name if they meet in the same solver session. But each proof runs in its own session,
-- and what we remember from one proof to the next (which functions are known to terminate, which
-- propositions are already proven) is remembered by name. So the name has to determine the
-- function throughout the run.
--
-- Comparing definitions needs care: The text SBV generates for the body of a function depends
-- on the lambda level at which the function is first encountered in a session, since the level is
-- part of the variable names. The very same function can thus have different renderings in different
-- sessions. If the rendering we have matches one that we have already accepted, at the same level, we are
-- done. Otherwise we compile both the function we have recorded and the one at hand at a fixed
-- level, and compare those. If they agree, we add the new rendering to the accepted ones.
-- The rendering also depends on the solver, as each proof can pick its own. So the comparison
-- is always done for the default configuration.
checkDefinitions :: TPState -> State -> IO ()
checkDefinitions TPState{definitions} st = do
   cur <- readIORef (rDefns st)
   ufs <- readIORef (rUserFuncs st)

   -- rDefns is keyed by the barified name, rUserFuncs is not.
   let compilers = Map.fromList [(barify nm, (l, c defaultSMTCfg)) | (nm, (_, l, c)) <- Map.toList ufs]

       check (nm, (d, _)) = do
          seen <- readIORef definitions
          let (lvl, mbCanon) = case Map.lookup nm compilers of
                                 Just (l, c) -> (Just l,  Just c)
                                 Nothing     -> (Nothing, Nothing)   -- Not user defined; SBV generates these with a fixed text
          case Map.lookup nm seen of
            Nothing -> modifyIORef' definitions $ Map.insert nm DefRecord { defRenderings = [(lvl, d)]
                                                                         , defCanonical  = maybe (Right Nothing) Left mbCanon
                                                                         }
            Just r@DefRecord{defRenderings, defCanonical}
              | any (\(l, d') -> l == lvl && smtDefEq d d') defRenderings
              -> pure ()
              | True
              -> do old <- either (fmap Just) pure defCanonical
                    new <- sequenceA mbCanon
                    case (old, new) of
                      (Just o, Just n) | smtDefEq o n -> modifyIORef' definitions $ Map.insert nm r { defRenderings = (lvl, d) : defRenderings
                                                                                                    , defCanonical  = Right old
                                                                                                    }
                      _                               -> conflictError nm

   mapM_ check (Map.toAscList cur)

-- | What we know about a function definition in a TP run.
data DefRecord = DefRecord { defRenderings :: [(Maybe (Maybe Int), SMTDef)]       -- ^ Accepted renderings, with the lambda level they were generated at.
                                                                                   --   The level is missing for definitions SBV itself generates.
                           , defCanonical  :: Either (IO SMTDef) (Maybe SMTDef)   -- ^ Rendering at a fixed level: How to compute it, or the result if we did.
                                                                                   --   The result is missing for definitions SBV itself generates.
                           }

-- | After proving a proposition, add the proof to the cache for future recall lookups.
addToProofCache :: forall a. (Typeable a, QuantifiedBool a) => a -> ProofObj -> TP ()
addToProofCache prop prf = do
  TPState{proofCache} <- getTPState
  fp <- liftIO $ propFingerprint prop
  let key = (fp, typeOf (Proxy @a))
  liftIO $ modifyIORef' proofCache $ Map.insertWith (\_ old -> prf : old) key [prf]

-- | Look up a cached proof for the given proposition. Only succeeds when in recall context
-- (i.e., called from within a recall wrapper). On cache hit, the returned ProofObj has
-- its 'aliases' field populated with the names of other proofs of the same proposition.
lookupProofCache :: forall a. (Typeable a, QuantifiedBool a) => a -> TP (Maybe ProofObj)
lookupProofCache prop = do
  TPState{proofCache, inRecallContext} <- getTPState
  inRecall <- liftIO $ readIORef inRecallContext
  if inRecall == 0
     then pure Nothing
     else do fp <- liftIO $ propFingerprint prop
             let key = (fp, typeOf (Proxy @a))
             cache <- liftIO $ readIORef proofCache
             pure $ case reverse <$> Map.lookup key cache of
               Nothing     -> Nothing
               Just []     -> Nothing
               Just (p:ps) -> Just p { aliases = [proofName q | q <- ps] }

-- | Return a cached proof, printing a brief "Q.E.D." line with optional "a.k.a." annotation.
returnCachedProof :: SMTConfig -> String -> ProofObj -> TP (Proof a)
returnCachedProof cfg nm prf = do
   let aka  = filter (/= nm) $ nub $ proofName prf : aliases prf
       prf' = prf { proofName = nm, wasCached = True, aliases = aka }
   liftIO $ printLemmaResult cfg False nm (dependencies prf) True aka
   pure $ Proof prf'

-- | The context in which we make a check-sat call
data TPProofContext = TPProofOneShot String      -- ^ A one shot proof, with string containing its name
                                     [ProofObj]  -- ^ Helpers used (latter only used for cex generation)
                    | TPProofStep    Bool        -- ^ A proof step. If Bool is true, then these are the assumptions for that step
                                     String      -- ^ Name of original goal
                                     [String]    -- ^ The helper "strings" given by the user
                                     [String]    -- ^ The step name, i.e., the name of the branch in the proof tree

-- | Run a TP proof, using the default configuration.
runTP :: TP a -> IO a
runTP = runTPWith defaultSMTCfg

-- | Run a TP proof, using the given configuration.
runTPWith :: SMTConfig -> TP a -> IO a
runTPWith cfg@SMTConfig{tpOptions = TPOptions{printStats}} (TP f) = do
   rDryRun    <- newIORef True
   rMaxRibbon <- newIORef 0

   let runPass c = do
         rStats       <- newIORef $ TPStats { noOfCheckSats = 0, solverElapsed = 0, qcElapsed = 0 }
         rCache       <- newIORef Map.empty
         rCfg         <- newIORef c
         rRecall      <- newIORef (0 :: Int)
         rMeasures    <- newIORef Set.empty
         rProductive  <- newIORef Set.empty
         rInfinite    <- newIORef Set.empty
         rEncountered <- newIORef Set.empty
         rDefinitions <- newIORef Map.empty
         let st = TPState { config               = rCfg
                           , stats               = rStats
                           , proofCache          = rCache
                           , inRecallContext     = rRecall
                           , measuresVerified    = rMeasures
                           , productiveVerified  = rProductive
                           , infiniteFunctions   = rInfinite
                           , measuresEncountered = rEncountered
                           , definitions         = rDefinitions
                           , dryRun              = rDryRun
                           , maxRibbon           = rMaxRibbon
                           }
         a <- runReaderT f st
         pure (a, st)

   -- Pass 1: Dry run to collect ribbon widths
   _ <- runPass ((tpQuiet True cfg){verbose = False})

   -- Pass 2: Real run with computed ribbon
   writeIORef rDryRun False
   ribbon <- readIORef rMaxRibbon
   let cfg' = cfg{tpOptions = (tpOptions cfg) { ribbonLength = max 20 (ribbon + 4) }}

   (mbT, (r, TPState{stats = rStats, measuresVerified = rMeasures, productiveVerified = rProductive, infiniteFunctions = rInfinite, measuresEncountered = rEncountered}))
       <- timeIf printStats $ runPass cfg'

   -- Print verified measures and productive functions
   verified    <- readIORef rMeasures
   productive  <- readIORef rProductive
   encountered <- readIORef rEncountered

   infinite    <- readIORef rInfinite

   unless (Set.null verified) $ printMeasures cfg' (Set.toAscList verified)
   unless (Set.null infinite) $ printInfinite cfg' (Set.toAscList infinite)

   -- Belt-and-suspenders: make sure all encountered measures have been verified.
   let missed = encountered `Set.difference` verified `Set.difference` productive

   unless (Set.null missed) $
     error $ "SBV.runTP: Internal error: The following functions have termination measures that were encountered but not verified: "
           ++ intercalate ", " (Set.toAscList missed)

   case mbT of
     Nothing -> pure ()
     Just t  -> do TPStats noOfCheckSats solverTime qcElapsed <- readIORef rStats

                   let stats = [ ("SBV",       showTDiff (t - solverTime - qcElapsed))
                               , ("Solver",    showTDiff solverTime)
                               , ("QC",        showTDiff qcElapsed)
                               , ("Total",     showTDiff t)
                               , ("Decisions", show noOfCheckSats)
                               ]

                   message cfg' $ '[' : intercalate ", " [k ++ ": " ++ v | (k, v) <- stats] ++ "]\n"
   pure r

-- | get the state
getTPState :: TP TPState
getTPState = ask

-- | Make a unique number in this TP run. We combine that context with the proof-count
tpGetNextUnique :: TP TPUnique
tpGetNextUnique = do st    <- getTPState
                     isDry <- liftIO $ readIORef (dryRun st)
                     (if isDry then TPDryRun else TPUser) <$> liftIO randomIO

-- | A proof script is run twice: First a dry run to figure out the layout of the output, in which no solver is called
-- and every proof step succeeds; and then the real run. The proofs produced by the dry run are thus worthless, and they
-- are marked as such. They should never be seen in a real run, since each run produces its own proofs. If we see
-- one, then it was taken out of the dry run by some trick (an exception, a mutable reference), so we refuse to use it.
rejectDryRunProofs :: TPState -> [ProofObj] -> IO ()
rejectDryRunProofs st ps = do
   isDry <- readIORef (dryRun st)
   unless isDry $
     case [proofName p | p <- ps, isDryRun (uniqId p)] of
       []  -> pure ()
       bad -> error $ unlines [ ""
                              , "*** Data.SBV.TP: Unproven results are used as proofs: " ++ intercalate ", " bad
                              , "***"
                              , "*** These were produced during the dry run of a proof script, in which nothing is proven."
                              , "*** A proof can only be used if it is the result of a completed call to runTP."
                              ]
  where isDryRun TPDryRun{} = True
        isDryRun _          = False

-- | get the configuration
getTPConfig :: TP SMTConfig
getTPConfig = do rCfg <- config <$> getTPState
                 liftIO (readIORef rCfg)

-- | set the configuration
setTPConfig :: SMTConfig -> TP ()
setTPConfig cfg = do st <- getTPState
                     liftIO (writeIORef (config st) cfg)

-- | Update stats
updStats :: MonadIO m => TPState -> (TPStats -> TPStats) -> m ()
updStats TPState{stats} u = liftIO $ modifyIORef' stats u

-- | Display the message if not quiet. Note that we don't print a newline; so the message must have it if needed.
message :: MonadIO m => SMTConfig -> String -> m ()
message SMTConfig{tpOptions = TPOptions{quiet}, redirectVerbose} s
  | quiet
  = pure ()
  | Just f <- redirectVerbose
  = liftIO $ appendFile f s
  | True
  = liftIO $ putStr s >> hFlush stdout

-- | Print the list of functions whose termination measures have been verified.
printMeasures :: SMTConfig -> [String] -> IO ()
printMeasures = printFunctions "Functions proven terminating"

-- | Print the list of productive functions that are certainly infinite, with a word of caution. The values SBV works
-- with (sequences, algebraic data types) are all finite, so such functions stand for ideal infinite values: Results
-- about them can be trusted only so long as their proofs do not rely on finiteness, which we cannot check.
printInfinite :: SMTConfig -> [String] -> IO ()
printInfinite cfg names = do
   printFunctions "Functions that are infinite" cfg names
   message cfg $ unlines [ "  These describe infinite lists, which SBV can only approximate."
                         , "  Read results that depend on them with care."
                         ]

-- | Print a list of function names under a header, wrapping lines to avoid excessively long output.
-- If the list fits on one line, it follows the header directly. Otherwise, it starts on a new line.
printFunctions :: String -> SMTConfig -> [String] -> IO ()
printFunctions header cfg names
  | length oneLine <= limit = message cfg $ header ++ ": " ++ oneLine ++ "\n"
  | True                    = message cfg $ header ++ ":\n  " ++ wrapped ++ "\n"
  where cleaned = nub (sort (map strip names))
        strip   = dropWhileEnd (== ' ') . takeWhile (/= '@')

        limit = 90

        oneLine = intercalate ", " cleaned

        wrapped = go limit cleaned

        go _ []     = ""
        go _ [n]    = n
        go r (n:ns) = let len  = length n + 2  -- account for ", "
                          rest = go (r - len) ns
                      in if r - len < 0 && r /= limit
                         then "\n  " ++ go limit (n:ns)
                         else case rest of
                                '\n':_ -> n ++ "," ++ rest
                                _      -> n ++ ", " ++ rest

-- | Start a proof. We return the number of characters we printed, so the finisher can align the result.
startTP :: SMTConfig -> Bool -> String -> Int -> TPProofContext -> IO Int
startTP cfg newLine what level ctx = do message cfg $ line ++ if newLine then "\n" else ""
                                        hFlush stdout
                                        pure (length line)
  where nm = case ctx of
               TPProofOneShot n _       -> n
               TPProofStep    _ _ hs ss -> intercalate "." ss ++ userHints hs

        tab = 2 * level

        line = replicate tab ' ' ++ what ++ ": " ++ nm

        userHints [] = ""
        userHints ss = " (" ++ intercalate ", " ss ++ ")"

-- | Finish a proof. First argument is what we got from the call of 'startTP' above.
finishTP :: SMTConfig -> String -> (Int, Maybe NominalDiffTime) -> [NominalDiffTime] -> IO ()
finishTP cfg@SMTConfig{tpOptions = TPOptions{ribbonLength}} what (skip, mbT) extraTiming =
   message cfg $ replicate (ribbonLength - skip) ' ' ++ what ++ timing ++ extras ++ "\n"
 where timing = maybe "" ((' ' :) . mkTiming) mbT
       extras = concatMap mkTiming extraTiming

       mkTiming t = '[' : showTDiff t ++ "]"

-- | Unique identifier for each proof.
data TPUnique = TPInternal        -- Axioms of TP itself, such as the induction schemas
              | TPHypothesis      -- An induction hypothesis: Only valid in the inductive step it is given to, and not a proven statement
              | TPSorry           -- sorry
              | TPQC              -- qc (quick-check)
              | TPNoTermCheck String -- a function we take on faith (smtFunctionNoTermination, smtProductiveFunction)
              | TPUser Int64      -- user given
              | TPDryRun Int64    -- produced by the dry run of a proof script: Nothing was proven. See 'rejectDryRunProofs'.
              deriving (NFData, Generic, Eq, Ord)

-- | Proof for a property. This type is left abstract, i.e., the only way to create on is via a
-- call to lemma/theorem etc., ensuring soundness. (Note that the trusted-code base here
-- is still large: The underlying solver, SBV, and TP kernel itself. But this
-- mechanism ensures we can't create proven things out of thin air, following the standard LCF
-- methodology.)
newtype Proof a = Proof { proofOf :: ProofObj -- ^ Get the underlying proof object
                        }

-- | Grab the underlying boolean in a proof. Useful in assumption contexts where we need a boolean
assumptionFromProof :: Proof a -> SBool
assumptionFromProof = getObjProof . proofOf

-- | The actual proof container
data ProofObj = ProofObj { dependencies :: [ProofObj]     -- ^ Immediate dependencies of this proof. (Not transitive)
                         , isUserAxiom  :: Bool           -- ^ Was this an axiom given by the user?
                         , getObjProof  :: SBool          -- ^ Get the underlying boolean
                         , getProp      :: Dynamic        -- ^ The actual proposition
                         , proofName    :: String         -- ^ User given name
                         , uniqId       :: TPUnique       -- ^ Unique identifier
                         , aliases      :: [String]       -- ^ Other names for proofs of the same proposition (populated on cache hit)
                         , wasCached    :: Bool           -- ^ Was this proof retrieved from the cache?
                         }

-- | Drop the instantiation part
shortProofName :: ProofObj -> String
shortProofName p | " @ " `isInfixOf` s = reverse . dropWhile isSpace . reverse . takeWhile (/= '@') $ s
                 | True                = s
   where s = proofName p

-- | Deduplicate proof objects by their unique id, keeping the first occurrence.
-- Same result as @nubBy ((==) \`on\` uniqId)@, but O(n log n) instead of O(n^2).
nubByUniqId :: [ProofObj] -> [ProofObj]
nubByUniqId = go Set.empty
  where go _    []     = []
        go seen (p:ps)
          | u `Set.member` seen =     go seen ps
          | True                = p : go (Set.insert u seen) ps
          where u = uniqId p

-- | Nicely format a bunch of proof-names, shortened and uniquified. Note that if we get a dependency
-- via multiple routes, they can get different uniqid's; so we do a bit of compression here.
shortProofNames :: [ProofObj] -> String
shortProofNames ps = intercalate "; " $ filter (not . null) [axiomNote, intercalate ", " (map merge (compress (sort (map shortProofName others))) ++ infiniteNote)]
 where -- Axioms the user asserted are reported together, up front: "Axiom a", "Axioms a, b"
       (axioms, rest) = partition isUserAxiom (nubByUniqId ps)

       axiomNote = case nub (sort (map shortProofName axioms)) of
                     []  -> ""
                     [a] -> "Axiom " ++ a
                     as  -> "Axioms " ++ intercalate ", " as

       compress []     = []
       compress (a:as) = case span (a ==) as of
                           (same, other) -> (a, length same + 1) : compress other
       merge (n, 1) = n
       merge (n, x) = n ++ " (x" ++ show x ++ ")"

       -- Functions that are infinite are reported together: "f is infinite", "f and g are infinite", "f, g, and h are infinite"
       (infinites, others) = partition (isJust . infiniteFunction) rest

       infiniteFunction ProofObj{uniqId = TPNoTermCheck what} = stripSuffix " is infinite" what
       infiniteFunction _                                     = Nothing

       stripSuffix suf str = reverse <$> stripPrefix (reverse suf) (reverse str)

       infiniteNote = case nub (sort (mapMaybe infiniteFunction infinites)) of
                        []     -> []
                        [f]    -> [f ++ " is infinite"]
                        [f, g] -> [f ++ " and " ++ g ++ " are infinite"]
                        fs     -> [intercalate ", " (init fs) ++ ", and " ++ last fs ++ " are infinite"]

-- | Keeping track of where the sorry originates from. Used in displaying dependencies.
newtype RootOfTrust = RootOfTrust (Maybe [ProofObj])

-- | Show instance for t'RootOfTrust'
instance Show RootOfTrust where
  show (RootOfTrust mbp) = case mbp of
                             Nothing -> "Nothing"
                             Just ps -> "Just [" ++ shortProofNames ps ++ "]"

-- | Trust forms a semigroup
instance Semigroup RootOfTrust where
   RootOfTrust as <> RootOfTrust bs = RootOfTrust $ nubByUniqId <$> (as <> bs)

-- | Trust forms a monoid
instance Monoid RootOfTrust where
  mempty = RootOfTrust Nothing

-- | NFData ignores the getProp field
instance NFData ProofObj where
  rnf (ProofObj dependencies isUserAxiom getObjProof _getProp proofName uniqId aliases wasCached) =     rnf dependencies
                                                                                                 `seq` rnf isUserAxiom
                                                                                                 `seq` rnf getObjProof
                                                                                                 `seq` rnf proofName
                                                                                                 `seq` rnf uniqId
                                                                                                 `seq` rnf aliases
                                                                                                 `seq` rnf wasCached

-- | Dependencies of a proof, in a tree format.
data ProofTree = ProofTree ProofObj [ProofTree]

-- | Return all the proofs this particular proof depends on, transitively
getProofTree :: ProofObj -> ProofTree
getProofTree p = ProofTree p $ map getProofTree (dependencies p)

-- | Turn dependencies to a container tree, for display purposes
depsToTree :: Bool -> [TPUnique] -> (String -> Int -> Int -> a) -> (Int, ProofTree) -> ([TPUnique], Tree a)
depsToTree shouldCompress visited xform (cnt, ProofTree top ds) = (nVisited, Node (xform nTop cnt (length chlds)) chlds)
  where nTop = shortProofName top
        uniq = uniqId top

        (nVisited, chlds)
           | shouldCompress && uniq `elem` visited = (visited, [])
           | shouldCompress                        = walk (uniq : visited) (compress (filter interesting ds))
           | True                                  = walk         visited  (map (1,) (filter interesting ds))

        walk v []     = (v, [])
        walk v (c:cs) = let (v',  t)  = depsToTree shouldCompress v xform c
                            (v'', ts) = walk v' cs
                        in (v'', t : ts)

        -- Don't show internal axioms, not interesting
        interesting (ProofTree p _) = case uniqId p of
                                        TPInternal    -> False
                                        TPHypothesis  -> False
                                        TPSorry       -> True
                                        TPQC          -> True
                                        TPNoTermCheck{} -> True
                                        TPUser{}      -> True
                                        TPDryRun{}    -> True

        -- If a proof is used twice in the same proof, compress it
        compress :: [ProofTree] -> [(Int, ProofTree)]
        compress []       = []
        compress (p : ps) = (1 + length [() | (_, True) <- filtered], p) : compress [d | (d, False) <- filtered]
          where filtered = [(d, uniqId p' == curUniq) | d@(ProofTree p' _) <- ps]
                curUniq  = case p of
                             ProofTree curProof _ -> uniqId curProof

-- | Display the proof tree as ASCII text. The first argument is if we should compress the tree, showing only the first
-- use of any sublemma.
showProofTree :: Bool -> Proof a -> String
showProofTree compress d = showTree $ snd $ depsToTree compress [] sh (1, getProofTree (proofOf d))
    where sh nm 1 _ = nm
          sh nm x _= nm ++ " (x" ++ show x ++ ")"

-- | Display the tree as an html doc for rendering purposes.
-- The first argument is if we should compress the tree, showing only the first
-- use of any sublemma. Second is the path (or URL) to external CSS file, if needed.
showProofTreeHTML :: Bool -> Maybe FilePath -> Proof a -> String
showProofTreeHTML compress mbCSS p = htmlTree mbCSS $ snd $ depsToTree compress [] nodify (1, getProofTree (proofOf p))
  where nodify :: String -> Int -> Int -> NodeInfo
        nodify nm cnt dc = NodeInfo { nodeBehavior = InitiallyExpanded
                                    , nodeName     = nm
                                    , nodeInfo     = spc (used cnt) ++ depCount dc
                                    }
        used 1 = ""
        used n = "Used " ++ show n ++ " times."

        spc "" = ""
        spc s  = s ++ " "

        depCount 0 = ""
        depCount 1 = "Has one dependency."
        depCount n = "Has " ++ show n ++ " dependencies."

-- | Show instance for t'Proof'
instance Typeable a => Show (Proof a) where
  show p@(Proof ProofObj{proofName = nm, isUserAxiom}) = '[' : tag ++ "] " ++ nm ++ " :: " ++ pretty (show (typeOf p))
    where tag | isUserAxiom                         = "Axiom"
              | uniqId (proofOf p) == TPHypothesis  = "Hypothesis"
              | True                                = sh (rootOfTrust p)

          sh (RootOfTrust Nothing)   = "Proven"
          sh (RootOfTrust (Just ps)) = "Modulo: " ++ shortProofNames ps

          -- More mathematical notation for types.
          pretty :: String -> String
          pretty = charToString . compress . unwords . walk . words . concatMap (\c -> if c == ',' then " , " else [c]) . clean
            where fa v = ['Ɐ' : unQuote v, "∷"]
                  ex v = ['∃' : unQuote v, "∷"]

                  -- Remove spaces before commas: "foo , bar" -> "foo, bar"
                  compress (' ' : ',' : rest) = compress (',' : rest)
                  compress (c : rest)         = c : compress rest
                  compress []                 = []

                  -- Replace [Char] with String everywhere
                  charToString ('[':'C':'h':'a':'r':']':rest) = "String" ++ charToString rest
                  charToString (c:rest)                       = c : charToString rest
                  charToString []                             = []

                  walk ("SBV"    : "Bool" : rest) = walk $ "Bool" :  rest
                  walk ("Forall" : xs     : rest) = walk $ fa xs  ++ rest
                  walk ("Exists" : xs     : rest) = walk $ ex xs  ++ rest
                  walk ("->"              : rest) = walk $ "→"    :  rest

                  -- handle the double case. This isn't quite solid, but it does the trick.
                  walk ("((Forall" : xs : t1 : "," : "(Forall" : ys : t2 : rest) = ap (fa xs) ++ [np t1 ++ ","] ++ fa ys ++ [np t2] ++ walk rest
                     where -- remove a closing paren from the end if it's there
                           np s | ")" `isSuffixOf` s = init s
                                | True               = s
                           -- add open paren to the first word
                           ap (t : ts) = ('(':t) : ts
                           ap []       = []

                  -- Otherwise, pass along
                  walk (c : cs) = c : walk cs
                  walk []       = []

          -- Strip of Proof (...)
          clean :: String -> String
          clean s | pre `isPrefixOf` s && suf `isSuffixOf` s
                  = reverse . drop (length suf) . reverse . drop (length pre) $ s
                  | True
                  = s
            where pre = "Proof ("
                  suf = ")"

-- | A manifestly false theorem. This is useful when we want to prove a theorem that the underlying solver
-- cannot deal with, or if we want to postpone the proof for the time being. TP will keep
-- track of the uses of 'sorry' and will print them appropriately while printing proofs.
-- NB. We keep this as a t'ProofObj' as opposed to a t'Proof' as it is then easier to use it as a lemma helper.
sorry :: ProofObj
sorry = ProofObj { dependencies = []
                 , isUserAxiom  = False
                 , getObjProof  = label "sorry" (quantifiedBool p)
                 , getProp      = toDyn p
                 , proofName    = "sorry"
                 , uniqId       = TPSorry
                 , aliases      = []
                 , wasCached    = False
                 }
  where -- ideally, I'd rather just use
        --   p = sFalse
        -- but then SBV constant folds the boolean, and the generated script
        -- doesn't contain the actual contents, as SBV determines unsatisfiability
        -- itself. By using the following proposition (which is easy for the backend
        -- solver to determine as false, we avoid the constant folding.
        p (Forall @"__sbvTP_sorry" (x :: SBool)) = label "SORRY: TP, proof uses \"sorry\"" x

-- | Quick-check uses this proof. It's equivalent to sorry, really; except for its name
quickCheckProof :: ProofObj
quickCheckProof = ProofObj { dependencies = []
                           , isUserAxiom  = False
                           , getObjProof  = label "quickCheck" (quantifiedBool p)
                           , getProp      = toDyn p
                           , proofName    = "quickCheck"
                           , uniqId       = TPQC
                           , aliases      = []
                           , wasCached    = False
                           }
  where -- ideally, I'd rather just use
        --   p = sFalse
        -- but then SBV constant folds the boolean, and the generated script
        -- doesn't contain the actual contents, as SBV determines unsatisfiability
        -- itself. By using the following proposition (which is easy for the backend
        -- solver to determine as false, we avoid the constant folding.
        p (Forall @"__sbvTP_quickCheck" (x :: SBool)) = label "QUICKCHECK: TP, proof uses \"qc\"" x

-- | A proof object representing a function that we take on faith. When a function is defined with
-- 'Data.SBV.smtFunctionNoTermination', its termination is assumed but not proven. When it is defined
-- with 'Data.SBV.smtProductiveFunction', it may not terminate at all, and if it is certainly infinite then
-- there is nothing that satisfies its definition. Any proof that depends on such a function is marked
-- as modulo this assumption in its root of trust. The boolean is 'True' if the function is certainly infinite.
noTermCheckProof :: (String, Bool) -> ProofObj
noTermCheckProof (nm, infinite) = ProofObj { dependencies = []
                                             , isUserAxiom  = False
                                             , getObjProof  = sTrue
                                             , getProp      = toDyn True
                                             , proofName    = what
                                             , uniqId       = TPNoTermCheck what
                                             , aliases      = []
                                             , wasCached    = False
                                             }
  where what | infinite = nm ++ " is infinite"
             | True       = nm ++ " termination"

-- | Proof objects for the functions that the given session takes on faith. We also note down the
-- ones that are certainly infinite, so we can warn about them at the end of the run.
uncheckedProofs :: TPState -> State -> IO [ProofObj]
uncheckedProofs tpSt st = do
   fns <- uncheckedFunctions <$> readIORef (rNoTermCheckFunctions st)
   modifyIORef' (infiniteFunctions tpSt) (Set.union (Set.fromList [nm | (nm, True) <- fns]))
   pure $ map noTermCheckProof fns

-- | Calculate the root of trust. The returned list of proofs, if any, will need to be sorry and quickcheck free to
-- have the given proof to be sorry-free. Axioms asserted by the user are part of the result: A proof that uses them
-- is only as good as those axioms are.
rootOfTrust :: Proof a -> RootOfTrust
rootOfTrust = rot True . proofOf
  where rot atTop p@ProofObj{uniqId = curUniq, dependencies, isUserAxiom} = compress res
          where res = case curUniq of
                        TPUser {} | isUserAxiom -> RootOfTrust $ Just [p]
                        TPInternal    -> RootOfTrust Nothing
                        TPHypothesis
                          | atTop     -> RootOfTrust $ Just [p]   -- On its own, a hypothesis is not a proof
                          | True      -> RootOfTrust Nothing      -- As a dependency, it was discharged by the induction
                        TPQC          -> RootOfTrust $ Just [quickCheckProof]
                        TPSorry       -> RootOfTrust $ Just [sorry]
                        TPNoTermCheck{} -> RootOfTrust $ Just [p]
                        TPUser {}     -> self <> foldMap (rot False) dependencies
                        TPDryRun{}    -> RootOfTrust $ Just [p{proofName = "dry run, nothing is proven"}]

                -- if sorry or quickcheck is one of our direct dependencies, then we trust this proof.
                -- Note that we skip this at the top. Why? at that level, we want to see the direct
                -- dependency. But if we're down at a lower level, we just want to pick up
                self | atTop                     = mempty
                     | any isUnsafe dependencies = RootOfTrust $ Just [p]
                     | True                      = mempty

                isUnsafe ProofObj{uniqId = u} = u `elem` [TPSorry, TPQC]

                -- If sorry is present, it dominates everything else. Otherwise keep all.
                compress (RootOfTrust mbps) = RootOfTrust $ reduce <$> mbps
                  where reduce ps
                          | any (\o -> uniqId o == TPSorry) ps = [sorry]
                          | True                               = ps

-- | Print a one-line lemma result: @Lemma: name  Q.E.D. [Modulo: ...] [Cached] (a.k.a. ...)@
printLemmaResult :: SMTConfig -> Bool -> String -> [ProofObj] -> Bool -> [String] -> IO ()
printLemmaResult cfg verboseFlag nm deps cached aka = do
   tab <- startTP cfg verboseFlag "Lemma" 0 (TPProofOneShot nm [])
   finishTP cfg ("Q.E.D." ++ concludeModulo deps ++ cacheStr ++ akaStr) (tab, Nothing) []
 where cacheStr | cached = " [Cached]"
                | True   = ""
       akaStr   | null aka = ""
                | True     = " (a.k.a. " ++ intercalate ", " aka ++ ")"

-- | Calculate the modulo string for dependencies
concludeModulo :: [ProofObj] -> String
concludeModulo by = case foldMap (rootOfTrust . Proof) by of
                      RootOfTrust (Just ps) | rest@(_:_) <- filter (not . assumed) ps -> " [Modulo: " ++ shortProofNames rest ++ "]"
                      _                                                               -> ""
  where -- Axioms and induction hypotheses are what the user is working with, we don't repeat them at each step
        assumed ProofObj{isUserAxiom, uniqId} = isUserAxiom || uniqId == TPHypothesis

-- | Make TP proofs quiet. Note that this setting will be effective with the
-- call to 'runTP'\/'runTPWith', i.e., if you change the solver in a call to 'Data.SBV.TP.lemmaWith'\/'Data.SBV.TP.theoremWith', we
-- will inherit the quiet settings from the surrounding environment.
tpQuiet :: Bool -> SMTConfig -> SMTConfig
tpQuiet b cfg = cfg{tpOptions = (tpOptions cfg) { quiet = b }}

-- | Make TP proofs produce statistics. Note that this setting will be effective with the
-- call to 'runTP'\/'runTPWith', i.e., if you change the solver in a call to 'Data.SBV.TP.lemmaWith'\/'Data.SBV.TP.theoremWith', we
-- will inherit the statistics settings from the surrounding environment.
tpStats :: SMTConfig -> SMTConfig
tpStats cfg = cfg{tpOptions = (tpOptions cfg) { printStats = True }}


-- | When proving assumptions for each step, print them as well. Normally, SBV doesn't
-- print assumptions in each proof step, though it does prove them as they are typically trivial.
-- But in certain cases seeing them would be helpful.
tpAsms :: SMTConfig -> SMTConfig
tpAsms cfg = cfg{tpOptions = (tpOptions cfg) { printAsms = True }}

-- | Create a t'MeasureHelper' from a TP proof action. During measure verification,
-- the proof is run to confirm the property holds, and the proven property is extracted
-- and asserted as an axiom in the measure verification session. The solver configuration
-- is inherited from the measure verification context, with output suppressed.
--
-- A measure helper is part of the termination argument, which puts two restrictions on it. First,
-- it cannot refer to the function whose termination it helps establish: That would be assuming what
-- we are trying to prove. (If you need a property of the results of recursive calls, use
-- 'Data.SBV.smtFunctionWithContract' instead.) Second, its proof must be unconditional: It cannot
-- rely on 'sorry', quick-check, or functions whose termination is not checked.
--
-- Example usage with 'Data.SBV.smtFunctionWithMeasure':
--
-- @
-- normalize = smtFunctionWithMeasure "normalize"
--               (\\f -> tuple (ifComplexity f, ifDepth f)
--               , [measureLemma ifDepthNonNeg, measureLemma ifComplexityPos]
--               )
--             $ \\f -> ...
-- @
measureLemma :: forall a. (QuantifiedBool a, Typeable a) => TP (Proof a) -> MeasureHelper
measureLemma tp = MeasureHelper $ \cfg -> runMeasureHelperProof "measureLemma" cfg tp

-- | Like 'measureLemma', but using the given solver configuration, ignoring the
-- one from the measure verification context.
measureLemmaWith :: forall a. (QuantifiedBool a, Typeable a) => SMTConfig -> TP (Proof a) -> MeasureHelper
measureLemmaWith userCfg tp = MeasureHelper $ \cfg -> runMeasureHelperProof "measureLemmaWith" (inherit cfg) tp
  where -- We use the solver the user asked for, but must keep track of whose termination we're establishing
        inherit cfg = userCfg{tpOptions = (tpOptions userCfg){measuresBeingVerified = measuresBeingVerified (tpOptions cfg)}}

-- | Run the proof of a measure helper, and extract the proven property. The proof must be unconditional:
-- A measure helper is asserted as an axiom during the termination check, and a function is reported
-- as terminating without any qualification. So, we can't accept a helper that relies on 'sorry',
-- on quick-check, or on functions whose termination was not checked.
runMeasureHelperProof :: forall a. (QuantifiedBool a, Typeable a) => String -> SMTConfig -> TP (Proof a) -> IO SBool
runMeasureHelperProof what cfg tp = do
  proof <- runTPWith (tpQuiet True cfg) tp
  case rootOfTrust proof of
    RootOfTrust (Just ps) | not (all isUserAxiom ps)
                          -> error $ unlines [ ""
                                             , "*** Data.SBV." ++ what ++ ": Measure helper is not fully proven."
                                             , "***"
                                             , "***   Helper   : " ++ proofName (proofOf proof)
                                             , "***   Relies on: " ++ shortProofNames ps
                                             , "***"
                                             , "*** A measure helper is used as an axiom while establishing termination,"
                                             , "*** hence its proof cannot depend on unproven assumptions."
                                             ]
    _                     -> pure ()
  case fromDynamic @a (getProp (proofOf proof)) of
    Just prop -> pure (quantifiedBool prop)
    Nothing   -> error $ "Data.SBV." ++ what ++ ": impossible type mismatch in measure helper"
