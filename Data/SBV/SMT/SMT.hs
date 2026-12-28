-----------------------------------------------------------------------------
-- |
-- Module    : Data.SBV.SMT.SMT
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Abstraction of SMT solvers
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleInstances          #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE NamedFieldPuns             #-}
{-# LANGUAGE NumericUnderscores         #-}
{-# LANGUAGE OverloadedStrings          #-}
{-# LANGUAGE RankNTypes                 #-}
{-# LANGUAGE ScopedTypeVariables        #-}
{-# LANGUAGE TypeApplications           #-}
{-# LANGUAGE UndecidableInstances       #-}
{-# LANGUAGE ViewPatterns               #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Data.SBV.SMT.SMT (
       -- * Model extraction
         Modelable(..)
       , SatModel(..), genParse
       , extractModels, getModelValues
       , getModelDictionaries
       , displayModels, showModel, shCV, showModelDictionary

       -- * Standard prover engine
       , standardEngine

       -- * Results of various tasks
       , ThmResult(..)
       , SatResult(..)
       , AllSatResult(..), allSatTracksFunction, allSatFunctionNotes
       , SafeResult(..)
       , OptimizeResult(..)
       )
       where

import qualified Control.Exception as C

import Control.Concurrent.Async (concurrently)
import Control.DeepSeq    (NFData(..))
import Control.Monad      (zipWithM, mplus, when)
import Data.Char          (isAscii, isSpace)
import Data.Maybe         (isJust, isNothing, mapMaybe)
import Data.Int           (Int8, Int16, Int32, Int64)
import Data.List          (intercalate, isPrefixOf, isSuffixOf, transpose, isInfixOf, unsnoc)
import Data.Word          (Word8, Word16, Word32, Word64)

import GHC.TypeLits
import Data.Proxy

import Data.IORef (newIORef, readIORef, writeIORef)

import System.Directory   (findExecutable)
import System.Environment (getEnv, lookupEnv)
import System.Exit        (ExitCode(..))
import System.IO          (IOMode(WriteMode), openFile, hClose, hFlush, hGetContents', hGetLine, hReady, hGetChar)
import System.IO.Error    (ioeGetHandle, isResourceVanishedError)
import System.Process     (runInteractiveProcess, waitForProcess, terminateProcess)

import qualified Data.Map.Strict as M
import qualified Data.Text       as T
import qualified Data.Text.IO    as TIO
import Text.Read (readMaybe)

import Data.SBV.Core.AlgReals
import Data.SBV.Core.Data
import Data.SBV.Control.Types (CheckSatResult(Unk))
import Data.SBV.Core.Symbolic (SMTEngine, State(..), ModelState(Checked), mustIgnoreVar, ProgInfo(..))
import Data.SBV.Core.Concrete (showCV, showCVArg)
import Data.SBV.Core.Kind     (showBaseKind, intOfProxy, BVIsNonZero, sameModelKind, hasUninterpretedSorts)

import Data.SBV.Core.SizedFloats(FloatingPoint(..))

import Data.SBV.SMT.Utils     ( showTimeoutValue, alignPlain, debug, mergeSExpr, SBVException(..)
                              , startTranscript, recordTranscript, finalizeTranscript, recordEndTime, recordException, TranscriptMsg(..)
                              )

import Data.SBV.Utils.PrettyNum
import Data.SBV.Utils.Lib       (joinArgs, splitArgs, needsBars, showText, unQuote)
import Data.SBV.Utils.SExpr     (startSExpr, scanReplyLine, completeSExpr, inQuotedToken, nameSupply)

import qualified System.Timeout as Timeout (timeout)

import Numeric

import qualified Data.SBV.Utils.CrackNum as CN

-- | Extract the final configuration from a result
resultConfig :: SMTResult -> SMTConfig
resultConfig (Unsatisfiable c _  ) = c
resultConfig (Satisfiable   c _  ) = c
resultConfig (DeltaSat      c _ _) = c
resultConfig (SatExtField   c _  ) = c
resultConfig (Unknown       c _  ) = c
resultConfig (ProofError    c _ _) = c

-- | A 'Data.SBV.prove' call results in a t'ThmResult'
newtype ThmResult = ThmResult SMTResult
                  deriving NFData

-- | A 'Data.SBV.sat' call results in a t'SatResult'
-- The reason for having a separate t'SatResult' is to have a more meaningful 'Show' instance.
newtype SatResult = SatResult SMTResult
                  deriving NFData

-- | An 'Data.SBV.allSat' call results in a t'AllSatResult'
data AllSatResult = AllSatResult { allSatMaxModelCountReached  :: !Bool          -- ^ Did we reach the user given model count limit?
                                 , allSatSolverReturnedUnknown :: !Bool          -- ^ Did the solver report unknown at the end?
                                 , allSatSolverReturnedDSat    :: !Bool          -- ^ Did the solver report delta-satisfiable at the end?
                                 , allSatResults               :: ![SMTResult]   -- ^ All satisfying models
                                 }

-- | A 'Data.SBV.safe' call results in a t'SafeResult'
newtype SafeResult = SafeResult (Maybe String, String, SMTResult)

-- | Result of 'Data.SBV.optimize' or 'Data.SBV.Control.getOptimizeResult'.
-- In a 'ParetoResult', 'True' means the requested limit was reached.
-- With 'False', enumeration is complete unless the list ends in 'Unknown',
-- which records why the solver stopped after the preceding models.
data OptimizeResult = LexicographicResult SMTResult
                    | ParetoResult        (Bool, [SMTResult])
                    | IndependentResult   [(String, SMTResult)]

-- | What's the precision of a delta-sat query?
getPrecision :: SMTResult -> Maybe String -> String
getPrecision r queriedPrecision = case (queriedPrecision, dsatPrecision (resultConfig r)) of
                                   (Just s, _     ) -> s
                                   (_,      Just d) -> showFFloat Nothing d ""
                                   _                -> "tool default"

-- User friendly way of printing theorem results
instance Show ThmResult where
  show (ThmResult r) = showSMTResult "Q.E.D."
                                     "Unknown"
                                     "Falsifiable"
                                     "Falsifiable. Counterexample:\n"
                                     (\mbP -> "Delta falsifiable, precision: " ++ getPrecision r mbP ++ ". Counterexample:\n")
                                     "Falsifiable in an extension field:\n"
                                     r

-- User friendly way of printing satisfiability results
instance Show SatResult where
  show (SatResult r) = showSMTResult "Unsatisfiable"
                                     "Unknown"
                                     "Satisfiable"
                                     "Satisfiable. Model:\n"
                                     (\mbP -> "Delta satisfiable, precision: " ++ getPrecision r mbP ++ ". Model:\n")
                                     "Satisfiable in an extension field. Model:\n"
                                     r

-- User friendly way of printing safety results
instance Show SafeResult where
   show (SafeResult (mbLoc, msg, r)) = showSMTResult (tag "No violations detected")
                                                     (tag "Unknown")
                                                     (tag "Violated")
                                                     (tag "Violated. Model:\n")
                                                     (\mbP -> tag "Violated in a delta-satisfiable context, precision: " ++ getPrecision r mbP ++ ". Model:\n")
                                                     (tag "Violated in an extension field:\n")
                                                     r
        where loc   = maybe "" (++ ": ") mbLoc
              tag s = loc ++ msg ++ ": " ++ s

-- | A function table can refer to elements whose names are local to one model.
-- We cannot use such a table to block that interpretation in the next model.
allSatTracksFunction :: SBVType -> Bool
allSatTracksFunction (SBVType ks) = not (any hasUninterpretedSorts ks)

-- | Explain which displayed functions were excluded from the count. The
-- signatures are the same in every solution, so inspecting one suffices.
allSatFunctionNotes :: AllSatResult -> [String]
allSatFunctionNotes AllSatResult{allSatResults = Satisfiable _ m : _} =
  [ "Differences in " ++ show nm ++ " do not count as separate solutions because its type contains an uninterpreted sort."
  | (nm, (_, t, _)) <- modelUIFuns m, not (allSatTracksFunction t)
  ]
allSatFunctionNotes _ = []

-- The Show instance of AllSatResults.
instance Show AllSatResult where
  show r@AllSatResult { allSatMaxModelCountReached  = l
                      , allSatSolverReturnedUnknown = u
                      , allSatSolverReturnedDSat    = d
                      , allSatResults               = xs
                      } = go (0::Int) xs
    where
          notes = allSatFunctionNotes r

          go c (s:ss) = let c'      = c+1
                            (ok, o) = sh c' s
                        in c' `seq` if ok then o ++ "\n" ++ go c' ss else o
          go c [] = intercalate "\n" (summary : notes)
            where summary | l                    = "Search stopped since model count request was reached."
                          | d                    = "Search stopped since the result was delta-satisfiable."
                          | u                    = found ++ "Search stopped because the solver returned unknown."
                          | c == 0               = "No solutions found."
                          | c == 1 && null notes = "This is the only solution."
                          | c == 1               = "Found one solution."
                          | True                 = many
                  found | c == 0    = ""
                        | c == 1    = "Found one solution. "
                        | True      = many ++ " "
                  many = "Found " ++ show c ++ " different solutions."

          sh i c = (ok, showSMTResult "Unsatisfiable"
                                      "Unknown"
                                      (solution ++ ":\nSatisfiable") (solution ++ ":\n")
                                      (\mbP -> solution ++ " with delta-satisfiability, precision: " ++ getPrecision c mbP ++ ":\n")
                                      (solution ++ " in an extension field:\n")
                                      c)
              where solution = "Solution #" ++ show i
                    ok       = case c of
                                 Satisfiable{}   -> True
                                 Unsatisfiable{} -> False
                                 DeltaSat{}      -> False
                                 SatExtField{}   -> False
                                 Unknown{}       -> False
                                 ProofError{}    -> False

-- Show instance for optimization results
instance Show OptimizeResult where
  show res = case res of
               LexicographicResult r   -> sh id r

               IndependentResult   rs  -> multi "objectives" (map (uncurry shI) rs)

               ParetoResult (False, rs)
                 | Just (models, Unknown _ reason) <- unsnoc rs
                 -> intercalate "\n" $ zipWith shP [(1::Int)..] models
                                   ++ ["*** Pareto enumeration incomplete. Solver returned Unknown (" ++ show reason ++ ")."]
               ParetoResult (False, [r]) -> sh ("Unique pareto front: " ++) r
               ParetoResult (False, rs)  -> multi "pareto optimal values" (zipWith shP [(1::Int)..] rs)
               ParetoResult (True,  rs)  ->    multi "pareto optimal values" (zipWith shP [(1::Int)..] rs)
                                           ++ "\n*** Note: Pareto-front extraction was terminated as requested by the user."
                                           ++ "\n***       There might be many other results!"

       where multi w [] = "There are no " ++ w ++ " to display models for."
             multi _ xs = intercalate "\n" xs

             shI n = sh (\s -> "Objective "     ++ show n ++ ": " ++ s)
             shP i = sh (\s -> "Pareto front #" ++ show i ++ ": " ++ s)

             sh tag r = showSMTResult (tag "Unsatisfiable.")
                                      (tag "Unknown")
                                      (tag "Optimal with no assignments.")
                                      (tag "Optimal model:" ++ "\n")
                                      (\mbP -> tag "Optimal model with delta-satisfiability, precision: " ++ getPrecision r mbP ++ ":" ++ "\n")
                                      (tag "Optimal in an extension field:" ++ "\n")
                                      r

-- | Instances of 'SatModel' can be automatically extracted from models returned by the
-- solvers. The idea is that the sbv infrastructure provides a stream of CV's (constant values)
-- coming from the solver, and the type @a@ is interpreted based on these constants. Many typical
-- instances are already provided, so new instances can be declared with relative ease.
--
-- Minimum complete definition: 'parseCVs'
class SatModel a where
  -- | Given a sequence of constant-words, extract one instance of the type @a@, returning
  -- the remaining elements untouched. If the next element is not what's expected for this
  -- type you should return 'Nothing'
  parseCVs :: [CV] -> Maybe (a, [CV])

  -- | Given a parsed model instance, transform it using @f@, and return the result.
  -- The default definition for this method should be sufficient in most use cases.
  cvtModel :: (a -> Maybe b) -> Maybe (a, [CV]) -> Maybe (b, [CV])
  cvtModel f x = x >>= \(a, r) -> f a >>= \b -> pure (b, r)

  {-# MINIMAL parseCVs #-}

-- | Parse a signed/sized value from a sequence of CVs
genParse :: Integral a => Kind -> [CV] -> Maybe (a, [CV])
genParse k (x@(CV _ (CInteger i)):r) | kindOf x == k = Just (fromIntegral i, r)
genParse _ _                                         = Nothing

-- | Base case for 'SatModel' at unit type. Comes in handy if there are no real variables.
instance SatModel () where
  parseCVs xs = pure ((), xs)

-- | 'Bool' as extracted from a model
instance SatModel Bool where
  parseCVs xs = do (x, r) <- genParse KBool xs
                   pure ((x :: Integer) /= 0, r)

-- | 'Word8' as extracted from a model
instance SatModel Word8 where
  parseCVs = genParse (KBounded False 8)

-- | 'Int8' as extracted from a model
instance SatModel Int8 where
  parseCVs = genParse (KBounded True 8)

-- | 'Word16' as extracted from a model
instance SatModel Word16 where
  parseCVs = genParse (KBounded False 16)

-- | 'Int16' as extracted from a model
instance SatModel Int16 where
  parseCVs = genParse (KBounded True 16)

-- | 'Word32' as extracted from a model
instance SatModel Word32 where
  parseCVs = genParse (KBounded False 32)

-- | 'Int32' as extracted from a model
instance SatModel Int32 where
  parseCVs = genParse (KBounded True 32)

-- | 'Word64' as extracted from a model
instance SatModel Word64 where
  parseCVs = genParse (KBounded False 64)

-- | 'Int64' as extracted from a model
instance SatModel Int64 where
  parseCVs = genParse (KBounded True 64)

-- | 'Integer' as extracted from a model
instance SatModel Integer where
  parseCVs = genParse KUnbounded

-- | 'AlgReal' as extracted from a model
instance SatModel AlgReal where
  parseCVs (CV KReal (CAlgReal i) : r) = Just (i, r)
  parseCVs _                           = Nothing

-- | 'Float' as extracted from a model
instance SatModel Float where
  parseCVs (CV KFloat (CFloat i) : r) = Just (i, r)
  parseCVs _                          = Nothing

-- | 'Double' as extracted from a model
instance SatModel Double where
  parseCVs (CV KDouble (CDouble i) : r) = Just (i, r)
  parseCVs _                            = Nothing

-- | A general floating-point extracted from a model
instance (KnownNat eb, KnownNat sb) => SatModel (FloatingPoint eb sb) where
  parseCVs (CV (KFP ei si) (CFP fp) : r)
    | intOfProxy (Proxy @eb) == ei , intOfProxy (Proxy @sb) == si = Just (FloatingPoint fp, r)
  parseCVs _                                                      = Nothing

-- | Constructing models for 'WordN'
instance (KnownNat n, BVIsNonZero n) => SatModel (WordN n) where
  parseCVs = genParse (kindOf (undefined :: WordN n))

-- | Constructing models for 'IntN'
instance (KnownNat n, BVIsNonZero n) => SatModel (IntN n) where
  parseCVs = genParse (kindOf (undefined :: IntN n))

-- | Constructing models for t'ArrayModel'
instance (SatModel k, SatModel v) => SatModel (ArrayModel k v) where
  parseCVs (CV (KArray kk kv) (CArray (ArrayModel tbl def)) : r)
    | Just (def', _) <- parseCVs @v [CV kv def]
    , let convert (k, v) = do
            (k', _) <- parseCVs @k [CV kk k]
            (v', _) <- parseCVs @v [CV kv v]
            pure (k', v')
    , Just tbl' <- traverse convert tbl
    = Just (ArrayModel tbl' def', r)
  parseCVs _ = Nothing

-- | @CV@ as extracted from a model; trivial definition
instance SatModel CV where
  parseCVs (cv : r) = Just (cv, r)
  parseCVs []       = Nothing

-- | A rounding mode, extracted from a model. (Default definition suffices)
instance SatModel RoundingMode where
  parseCVs (CV k (CADT (s, [])) : r)
    | isRoundingMode k
    , Just mode <- s `lookup` [(show m, m) | m <- [minBound .. maxBound :: RoundingMode]]
    = Just (mode, r)
  parseCVs _ = Nothing

-- | 'String' as extracted from a model
instance {-# OVERLAPS #-} SatModel [Char] where
  parseCVs (CV _ (CString c):r) = Just (c, r)
  parseCVs _                    = Nothing

-- | 'Char' as extracted from a model
instance SatModel Char where
  parseCVs (CV _ (CChar c):r) = Just (c, r)
  parseCVs _                  = Nothing

-- | A list of values as extracted from a model. When reading a list, we
-- go as long as we can (maximal-munch). Note that this never fails, as
-- we can always return the empty list!
instance {-# OVERLAPPABLE #-} SatModel a => SatModel [a] where
  parseCVs [] = Just ([], [])
  parseCVs xs = case parseCVs xs of
                  Just (a, ys) -> case parseCVs ys of
                                    Just (as, zs) -> Just (a:as, zs)
                                    Nothing       -> Just ([], ys)
                  Nothing     -> Just ([], xs)

-- | Tuples extracted from a model
instance (SatModel a, SatModel b) => SatModel (a, b) where
  parseCVs as = do (a, bs) <- parseCVs as
                   (b, cs) <- parseCVs bs
                   pure ((a, b), cs)

-- | 3-Tuples extracted from a model
instance (SatModel a, SatModel b, SatModel c) => SatModel (a, b, c) where
  parseCVs as = do (a,      bs) <- parseCVs as
                   ((b, c), ds) <- parseCVs bs
                   pure ((a, b, c), ds)

-- | 4-Tuples extracted from a model
instance (SatModel a, SatModel b, SatModel c, SatModel d) => SatModel (a, b, c, d) where
  parseCVs as = do (a,         bs) <- parseCVs as
                   ((b, c, d), es) <- parseCVs bs
                   pure ((a, b, c, d), es)

-- | 5-Tuples extracted from a model
instance (SatModel a, SatModel b, SatModel c, SatModel d, SatModel e) => SatModel (a, b, c, d, e) where
  parseCVs as = do (a, bs)            <- parseCVs as
                   ((b, c, d, e), fs) <- parseCVs bs
                   pure ((a, b, c, d, e), fs)

-- | 6-Tuples extracted from a model
instance (SatModel a, SatModel b, SatModel c, SatModel d, SatModel e, SatModel f) => SatModel (a, b, c, d, e, f) where
  parseCVs as = do (a, bs)               <- parseCVs as
                   ((b, c, d, e, f), gs) <- parseCVs bs
                   pure ((a, b, c, d, e, f), gs)

-- | 7-Tuples extracted from a model
instance (SatModel a, SatModel b, SatModel c, SatModel d, SatModel e, SatModel f, SatModel g) => SatModel (a, b, c, d, e, f, g) where
  parseCVs as = do (a, bs)                  <- parseCVs as
                   ((b, c, d, e, f, g), hs) <- parseCVs bs
                   pure ((a, b, c, d, e, f, g), hs)

-- | Various SMT results that we can extract models out of.
class Modelable a where
  -- | Is there a model?
  modelExists :: a -> Bool

  -- | Extract assignments of a model, the result is a tuple where the first argument (if True)
  -- indicates whether the model was "probable". (i.e., if the solver returned unknown.)
  -- Returns 'Left' if the requested 'SatModel' cannot consume the entire assignment.
  getModelAssignment :: SatModel b => a -> Either String (Bool, b)

  -- | Extract a model dictionary. Extract a dictionary mapping the variables to
  -- their respective values as returned by the SMT solver. Also see `getModelDictionaries`.
  -- When names collide, inputs take precedence over uninterpreted constants,
  -- then observations. Other occurrences get the first available suffix
  -- @_0@, @_1@, etc. Explicit names are reserved even for hidden observations.
  getModelDictionary :: a -> M.Map String CV

  -- | Look up a model value by name. Returns 'Nothing' if the name is absent
  -- or the stored kind differs from the requested kind. Also see `getModelValues`.
  getModelValue :: forall b. SymVal b => String -> a -> Maybe b
  getModelValue v r = do cv <- v `M.lookup` getModelDictionary r
                         if sameModelKind (kindOf cv) (kindOf (Proxy @b))
                            then Just (fromCV cv)
                            else Nothing

  -- | Like 'getModelAssignment', returning 'Nothing' if there is no model
  -- or the requested type cannot decode the entire assignment.
  extractModel :: SatModel b => a -> Maybe b
  extractModel a = case getModelAssignment a of
                     Right (_, b) -> Just b
                     _            -> Nothing

  -- | Extract the objective values for this result, including bounds in
  -- an extension field. An 'IndependentResult' gives each numeric goal
  -- its own model with just that goal's optimum.
  getModelObjectives :: a -> M.Map String GeneralizedCV

  -- | Extract the value of an objective
  getModelObjectiveValue :: String -> a -> Maybe GeneralizedCV
  getModelObjectiveValue v r = v `M.lookup` getModelObjectives r

  -- | Extract model uninterpreted-functions
  getModelUIFuns :: a -> M.Map String (Bool, SBVType, Either String ([([CV], CV)], CV))

  -- | Extract the value of an uninterpreted-function as an association list
  getModelUIFunValue :: String -> a -> Maybe (Bool, SBVType, Either String ([([CV], CV)], CV))
  getModelUIFunValue v r = v `M.lookup` getModelUIFuns r

-- | Return all the models from an 'Data.SBV.allSat' call. A type mismatch
-- raises an error so that a failed extraction cannot hide a solution.
extractModels :: SatModel a => AllSatResult -> [a]
extractModels = map snd . allSatAssignments

-- Skip results without models. Unlike 'extractModel', the bulk APIs have
-- no way to report a decoding failure for an individual solution.
allSatAssignments :: SatModel a => AllSatResult -> [(Bool, a)]
allSatAssignments = mapMaybe assignment . allSatResults
  where assignment r = case getModelAssignment r of
                         Right a  -> Just a
                         Left msg -> case r of
                                       Satisfiable{} -> error msg
                                       DeltaSat{}    -> error msg
                                       _             -> Nothing

-- | Get dictionaries from an all-sat call. Similar to `getModelDictionary`.
getModelDictionaries :: AllSatResult -> [M.Map String CV]
getModelDictionaries AllSatResult{allSatResults = xs} = map getModelDictionary xs

-- | Extract value of a variable from an all-sat call. Similar to `getModelValue`.
getModelValues :: SymVal b => String -> AllSatResult -> [Maybe b]
getModelValues s AllSatResult{allSatResults = xs} =  map (s `getModelValue`) xs

-- | t'ThmResult' as a generic model provider
instance Modelable ThmResult where
  getModelAssignment (ThmResult r) = getModelAssignment r
  modelExists        (ThmResult r) = modelExists        r
  getModelDictionary (ThmResult r) = getModelDictionary r
  getModelObjectives (ThmResult r) = getModelObjectives r
  getModelUIFuns     (ThmResult r) = getModelUIFuns     r

-- | t'SatResult' as a generic model provider
instance Modelable SatResult where
  getModelAssignment (SatResult r) = getModelAssignment r
  modelExists        (SatResult r) = modelExists        r
  getModelDictionary (SatResult r) = getModelDictionary r
  getModelObjectives (SatResult r) = getModelObjectives r
  getModelUIFuns     (SatResult r) = getModelUIFuns     r

-- | 'SMTResult' as a generic model provider
instance Modelable SMTResult where
  getModelAssignment (Unsatisfiable _ _  ) = Left "SBV.getModelAssignment: Unsatisfiable result"
  getModelAssignment (Satisfiable   _   m) = (,) False <$> parseModelOut m
  getModelAssignment (DeltaSat      _ _ m) = (,) False <$> parseModelOut m
  getModelAssignment (SatExtField   _ _  ) = Left "SBV.getModelAssignment: The model is in an extension field"
  getModelAssignment (Unknown       _ m  ) = Left $ "SBV.getModelAssignment: Solver state is unknown: " ++ show m
  getModelAssignment (ProofError    _ s _) = error $ unlines $ "SBV.getModelAssignment: Failed to produce a model: " : s

  modelExists Unsatisfiable{} = False
  modelExists Satisfiable{}   = True
  modelExists DeltaSat{}      = True
  modelExists SatExtField{}   = False
  modelExists Unknown{}       = False -- don't risk it
  modelExists ProofError{}    = False

  getModelDictionary Unsatisfiable{}     = M.empty
  getModelDictionary (Satisfiable _   m) = M.fromList (modelAssocs m)
  getModelDictionary (DeltaSat    _ _ m) = M.fromList (modelAssocs m)
  getModelDictionary SatExtField{}       = M.empty
  getModelDictionary Unknown{}           = M.empty
  getModelDictionary ProofError{}        = M.empty

  getModelObjectives Unsatisfiable{}     = M.empty
  getModelObjectives (Satisfiable _ m  ) = M.fromList (modelObjectives m)
  getModelObjectives (DeltaSat    _ _ m) = M.fromList (modelObjectives m)
  getModelObjectives (SatExtField _ m  ) = M.fromList (modelObjectives m)
  getModelObjectives Unknown{}           = M.empty
  getModelObjectives ProofError{}        = M.empty

  getModelUIFuns Unsatisfiable{}     = M.empty
  getModelUIFuns (Satisfiable _ m  ) = M.fromList (modelUIFuns m)
  getModelUIFuns (DeltaSat    _ _ m) = M.fromList (modelUIFuns m)
  getModelUIFuns (SatExtField _ m  ) = M.fromList (modelUIFuns m)
  getModelUIFuns Unknown{}           = M.empty
  getModelUIFuns ProofError{}        = M.empty

-- | Decode the complete assignment, including a check for leftover values.
parseModelOut :: SatModel a => SMTModel -> Either String a
parseModelOut m = case parseCVs [c | (_, c) <- modelAssocs m] of
                   Just (x, []) -> Right x
                   Just (_, ys) -> Left $ "SBV.parseModelOut: Partially constructed model; remaining elements: " ++ show ys
                   Nothing      -> Left $ "SBV.parseModelOut: Cannot construct a model from: " ++ show m

-- | Given an 'Data.SBV.allSat' call, we typically want to iterate over it and print the results in sequence. The
-- 'displayModels' function automates this task by calling @disp@ on each result, consecutively. The first
-- 'Int' argument to @disp@ 'is the current model number. The second argument is a tuple, where the first
-- element indicates whether the model is alleged (i.e., if the solver is not sure, returning Unknown).
-- The arrange argument can sort the results in any way you like, if necessary.
-- As with 'extractModels', a type mismatch raises an error.
displayModels :: SatModel a => ([(Bool, a)] -> [(Bool, a)]) -> (Int -> (Bool, a) -> IO ()) -> AllSatResult -> IO Int
displayModels arrange disp result = do
    inds <- zipWithM display (arrange (allSatAssignments result)) [(1::Int)..]
    pure $ last (0:inds)
  where display r i = disp i r >> pure i

-- | Show an SMTResult; generic version
showSMTResult :: String -> String -> String -> String -> (Maybe String -> String) -> String -> SMTResult -> String
showSMTResult unsatMsg unkMsg satMsg satMsgModel dSatMsgModel satExtMsg result = case result of
  Unsatisfiable _ uc                   -> unsatMsg ++ showUnsatCore uc
  Satisfiable _ (SMTModel _ _ [] [] _) -> satMsg
  Satisfiable _   m                    -> satMsgModel    ++ showModel cfg m
  DeltaSat    _ p m                    -> dSatMsgModel p ++ showModel cfg m
  SatExtField _ (SMTModel b _ _ _ _)   -> satExtMsg   ++ showModelDictionary True False cfg b
  Unknown     _ r                      -> unkMsg ++ ".\n" ++ T.unpack ("  Reason: " `alignPlain` showText r)
  ProofError  _ [] Nothing             -> "*** An error occurred. No additional information available. Try running in verbose mode."
  ProofError  _ ls Nothing             -> "*** An error occurred.\n" ++ intercalate "\n" (map ("***  " ++) ls)
  ProofError  _ ls (Just r)            -> intercalate "\n" $  [ "*** " ++ l | l <- ls]
                                                            ++ [ "***"
                                                               , "*** Alleged model:"
                                                               , "***"
                                                               ]
                                                            ++ ["*** "  ++ l | l <- lines (showSMTResult unsatMsg unkMsg satMsg satMsgModel dSatMsgModel satExtMsg r)]

 where cfg = resultConfig result
       showUnsatCore Nothing   = ""
       showUnsatCore (Just xs) = ". Unsat core:\n" ++ intercalate "\n" ["    " ++ x | x <- xs]

-- | Show a model in human readable form. Ignore bindings to those variables that start
-- with "sbv.internal." and also those marked as "nonModelVar" in the config; as these are only for internal purposes
showModel :: SMTConfig -> SMTModel -> String
showModel cfg model
   | null uiFuncs
   = nonUIFuncs
   | True
   = sep nonUIFuncs ++ intercalate "\n\n" (map (showModelUI cfg) uiFuncs)
   where nonUIFuncs = showModelDictionary (null uiFuncs) False cfg [(n, RegularCV c) | (n, c) <- modelAssocs model]
         uiFuncs    = modelUIFuns model
         sep ""     = ""
         sep x      = x ++ "\n\n"

-- | Show bindings in a generalized model dictionary, tabulated
showModelDictionary :: Bool -> Bool -> SMTConfig -> [(String, GeneralizedCV)] -> String
showModelDictionary warnEmpty includeEverything cfg allVars
   | null allVars
   = warn "[There are no variables bound by the model.]"
   | null relevantVars
   = warn "[There are no model-variables bound by the model.]"
   | True
   = intercalate "\n" . display . map shM $ relevantVars
  where warn s = if warnEmpty then s else ""

        relevantVars  = filter (not . ignore) allVars
        ignore (T.pack -> s, _)
          | includeEverything = False
          | True              = mustIgnoreVar cfg s

        shM (s, RegularCV v) = let vs = shCV cfg s v in ((length s, s), (vlength vs, vs))
        shM (s, other)       = let vs = show other   in ((length s, s), (vlength vs, vs))

        display svs   = map line svs
           where line ((_, s), (_, v)) = "  " ++ right (nameWidth - length s) s ++ " = " ++ left (valWidth - lTrimRight (valPart v)) v
                 nameWidth             = maximum $ 0 : [l | ((l, _), _) <- svs]
                 valWidth              = maximum $ 0 : [l | (_, (l, _)) <- svs]

        right p s = s ++ replicate p ' '
        left  p s = replicate p ' ' ++ s
        vlength s = case dropWhile (/= ':') (reverse (takeWhile (/= '\n') s)) of
                      (':':':':r) -> length (dropWhile isSpace r)
                      _           -> length s -- conservative

        valPart ""          = ""
        valPart (':':':':_) = ""
        valPart (x:xs)      = x : valPart xs

        lTrimRight = length . dropWhile isSpace . reverse

-- | Show an uninterpreted function
showModelUI :: SMTConfig -> (String, (Bool, SBVType, Either String ([([CV], CV)], CV))) -> String
showModelUI cfg (nm, (isCurried, SBVType ts, interp))
  = intercalate "\n" $ case interp of
                         Left  e  -> ["  " ++ trim l | l <- [sig, e]]
                         Right ds -> ["  " ++ trim l | l <- sig : mkBody ds]
  where noOfArgs = length ts - 1

        trim = reverse . dropWhile isSpace . reverse

        (ats, rt) = case map (T.unpack . showBaseKind) ts of
                     []  -> error $ "showModelUI: Unexpected type: " ++ show (SBVType ts)
                     tss -> (init tss, last tss)

        -- signatures require parens if this is a non-ascii name, i.e., needs bars
        sigName | needsBars nm = '(' : nm ++ ")"
                | True         = nm

        sig | isCurried = sigName ++ " :: "  ++ intercalate " -> " ats ++  " -> " ++ rt
            | True      = sigName ++ " :: (" ++ intercalate ", "   ats ++ ") -> " ++ rt

        mkBody (defs, dflt) = map align body
          where ls       = map line defs
                body     = ls ++ [defLine]

                -- is the default an argument? This is likely to be z3 specific
                defVal = scv dflt
                defPos = case span (/= '!') defVal of
                           (_, '!':n) | Just (i :: Int) <- readMaybe n, i > 0 -> Just (i, nameSupply [] !! (i-1)) -- default is the ith argument
                           _                                                  -> Nothing                          -- default is a constant (or something else?)
                defLine = case defPos of
                            Just (i, a) | i > 0 -> (replicate (i - 1) "_" ++ a : replicate (noOfArgs - i) "_", a)
                            _                   -> (replicate noOfArgs "_",                                    defVal)

                colWidths = [maximum (0 : map length col) | col <- transpose (map fst body)]

                resWidth  = maximum  (0 : map (length . snd) body)

                align (xs, r) = nm ++ " " ++ merge (zipWith left colWidths xs) ++ " = " ++ left resWidth r
                   where left i x = take i (x ++ repeat ' ')

                         merge as | isCurried = unwords as
                                  | True      = '(' : intercalate ", " as ++ ")"

        -- NB. We'll ignore crackNum here. Seems to be overkill while displaying an
        -- uninterpreted function.
        scv = sh (printBase cfg)
          where sh 2  = T.unpack . binP
                sh 10 = showCV False
                sh 16 = T.unpack . hexP
                sh _  = show

        -- NB. If we have a float NaN/Infinity/+0/-0 etc. these will
        -- simply print as is, but will not be valid patterns. (We
        -- have the semi-goal of being able to paste these definitions
        -- in a Haskell file.) For the time being, punt on this, but
        -- we might want to do this properly later somehow. (Perhaps
        -- using some sort of a view pattern.)
        line :: ([CV], CV) -> ([String], String)
        line (args, r) = (map arg args, scv r)
          where arg | isCurried = showCVArg scv
                    | True      = scv

-- | Show a constant value, in the user-specified base
shCV :: SMTConfig -> String -> CV -> String
shCV SMTConfig{printBase, crackNum, verbose, crackNumSurfaceVals} nm cv = cracked (sh printBase cv)
  where sh 2  = T.unpack . binS
        sh 10 = show
        sh 16 = T.unpack . hexS
        sh n  = \w -> show w ++ " -- Ignoring unsupported printBase " ++ show n ++ ", use 2, 10, or 16."

        cracked def
          | not crackNum = def
          | True         = case CN.crackNum cv verbose (nm `lookup` crackNumSurfaceVals) of
                             Nothing -> def
                             Just cs -> def ++ "\n" ++ cs

-- | Helper function to spin off to an SMT solver.
pipeProcess :: SMTConfig -> State -> String -> [String] -> T.Text -> (State -> IO a) -> IO a
pipeProcess cfg ctx execName opts pgm continuation = do
    mbExecPath <- findExecutable execName
    case mbExecPath of
      Nothing      -> error $ unlines [ "Unable to locate executable for " ++ show (name (solver cfg))
                                      , "Executable specified: " ++ show execName
                                      ]

      Just execPath -> runSolver cfg ctx execPath opts pgm continuation

-- Communication-level timeouts (microseconds). These are NOT solver timeouts
-- (i.e., how long check-sat takes); they govern how long SBV waits for the
-- solver process to respond to individual IPC commands.
--
-- Adjust via the @SBV_COMM_TIMEOUT_FACTOR@ environment variable (default: 1).
-- For instance, setting it to 2 doubles all communication timeouts.

-- | Timeout for @set-option@ commands (expected to be fast).
setCommandTimeOut :: Int
setCommandTimeOut = 2_000_000   -- 2 seconds

-- | Timeout for subsequent response lines once the solver starts responding,
--   and for heartbeat\/sync-point reads.
defaultLineTimeOut :: Int
defaultLineTimeOut = 5_000_000  -- 5 seconds

-- | Read @SBV_COMM_TIMEOUT_FACTOR@ and return a function that scales timeout values.
-- If the variable is unset, the identity function is returned. If set to an invalid
-- value (not a positive number), an error is raised.
commTimeOutScaler :: IO (Int -> Int)
commTimeOutScaler = do
   mbFactor <- lookupEnv "SBV_COMM_TIMEOUT_FACTOR"
   case mbFactor of
     Nothing -> pure id
     Just s  -> case reads s of
                  [(f, "")] | f > (0 :: Double) -> pure (round . (f *) . fromIntegral)
                  _                              -> error $ "SBV_COMM_TIMEOUT_FACTOR: invalid value " ++ show s ++ ". Must be a positive number."

-- | A standard engine interface. Most solvers follow-suit here in how we "chat" to them..
standardEngine :: String
               -> String
               -> SMTEngine
standardEngine envName envOptName cfg ctx pgm continuation = do

    execName <-                    getEnv envName     `C.catch` (\(e :: C.SomeException) -> handleAsync e (pure (executable (solver cfg))))
    execOpts <- (splitArgs <$> getEnv envOptName) `C.catch` (\(e :: C.SomeException) -> handleAsync e (pure (options (solver cfg) cfg)))

    let cfg' = cfg {solver = (solver cfg) {executable = execName, options = const execOpts}}

    standardSolver cfg' ctx pgm continuation

-- | A standard solver interface. If the solver is SMT-Lib compliant, then this function should suffice in
-- communicating with it.
standardSolver :: SMTConfig       -- ^ The current configuration
               -> State           -- ^ Context in which we are running
               -> T.Text          -- ^ The program
               -> (State -> IO a) -- ^ The continuation
               -> IO a
standardSolver config ctx pgm continuation = do
    let msg s    = debug config ["** " <> s]
        smtSolver= solver config
        exec     = executable smtSolver
        opts     = options smtSolver config ++ extraArgs config
    msg $ "Calling: "  <> T.pack (exec ++ (if null opts then "" else " ") ++ joinArgs opts)
    rnf pgm `seq` pipeProcess config ctx exec opts pgm continuation

-- | An internal type to track of solver interactions
data SolverLine = SolverRegular   String -- ^ All is well
                | SolverTimeout   String -- ^ Timeout expired
                | SolverException String -- ^ Something else went wrong

-- | A variant of @readProcessWithExitCode@; except it deals with SBV continuations
runSolver :: SMTConfig -> State -> FilePath -> [String] -> T.Text -> (State -> IO a) -> IO a
runSolver cfg ctx execPath opts pgm continuation
 = C.mask $ \restore -> do
      scaler <- commTimeOutScaler

      -- The query can outlive runSolver. Transfer the open transcript to
      -- queryTerminate along with the process when the query is registered.
      tr <- traverse (`openFile` WriteMode) (transcript cfg)
      let closeTranscript = mapM_ hClose tr

          logQuery msgs = do debug cfg msgs
                             recordTranscript tr $ DebugMsg (T.unlines msgs)

          nm  = show (name (solver cfg))
          msg = debug cfg . map ("*** " <>)

          clean = preprocess (solver cfg)

          -- the very first command we send
          heartbeat = "(set-option :print-success true)"

          -- Scaled communication timeouts
          setCommandTO  = Just (scaler setCommandTimeOut)
          defaultLineTO = Just (scaler defaultLineTimeOut)

          -- Default SBVException with solver config baked in; callers override fields as needed
          solverException desc =
             let (errOut, description)
                    | "(error" `isPrefixOf` desc
                    = ( Just $ unQuote (dropWhile isSpace (dropWhile (not . isSpace) (init desc)))
                      , "Unexpected solver error"
                      )
                    | True
                    = (Nothing, desc)
             in SBVException { sbvExceptionDescription = description
                             , sbvExceptionSent        = Nothing
                             , sbvExceptionExpected    = Nothing
                             , sbvExceptionReceived    = Nothing
                             , sbvExceptionStdOut      = Nothing
                             , sbvExceptionStdErr      = errOut
                             , sbvExceptionExitCode    = Nothing
                             , sbvExceptionConfig      = cfg { solver = (solver cfg) { executable = execPath } }
                             , sbvExceptionReason      = Nothing
                             , sbvExceptionHint        = Nothing
                             }

      (send, writeBatch, ask, getResponseFromSolver, terminateSolver, cleanUp) <- do
                (inh, outh, errh, pid) <- runInteractiveProcess execPath opts Nothing Nothing
                  `C.onException` closeTranscript
                  `C.catch` \(e :: C.IOException) -> error $ unlines [ "Failed to start the external solver:\n" ++ show e
                                                                   , "Make sure you can start " ++ show execPath
                                                                   , "from the command line without issues."
                                                                   ]
                stopped <- newIORef Nothing

                let writeBatch commands = TIO.hPutStr inh (T.unlines commands) >> hFlush inh

                    send :: Maybe Int -> T.Text -> IO ()
                    send mbTimeOut command = do TIO.hPutStrLn inh (clean command)
                                                hFlush inh
                                                recordTranscript tr $ SentMsg command mbTimeOut

                    -- is this a set-command? Then we expect faster response; except for the heartbeat
                    isSetCommand = maybe False chk
                      where chk cmd = "(set-option :" `T.isPrefixOf` cmd && cmd /= heartbeat

                    -- Send one command and read its complete response.
                    ask :: Maybe Int -> T.Text -> IO String
                    ask mbTimeOut command =
                                  let -- solvers don't respond to empty lines or comments; we just pass back
                                      -- success in these cases to keep the illusion of everything has a response
                                      cmd = T.dropWhile isSpace command

                                  in if T.null cmd || ";" `T.isPrefixOf` cmd
                                     then pure "success"
                                     else do send mbTimeOut command
                                             getResponseFromSolver (Just command) mbTimeOut

                    -- Get a response from the solver, with an optional time-out on how long
                    -- to wait. Note that there's *always* a time-out once we get the
                    -- first line of response, as while the solver might take its time to respond,
                    -- once it starts responding successive lines should come quickly.
                    getResponseFromSolver :: Maybe T.Text -> Maybe Int -> IO String
                    getResponseFromSolver mbCommand mbTimeOut = do
                                response <- go startSExpr []
                                let collated = case response of
                                                 [line] -> line
                                                 ls     -> intercalate "\n" (reverse ls)
                                -- A solver error can itself contain a multiline string.
                                when ("(error" `isPrefixOf` collated) $
                                  readIORef (rModelState ctx) >>= reportError collated
                                recordTranscript tr $ RecvMsg collated
                                pure collated

                      where timeOutToUse isFirst
                              | isSetCommand mbCommand = setCommandTO
                              | isFirst                = mbTimeOut
                              | True                   = defaultLineTO

                            -- Some solvers supply a candidate model after Unknown.
                            -- Diagnose its absence only if the solver says so.
                            reportError reply st
                              | Checked Unk <- st
                              , Just cmd <- mbCommand
                              , "(get-value " `T.isPrefixOf` cmd
                              , Just reason <- sbvExceptionStdErr err
                              , "model is not available" `isSuffixOf` reason
                              = C.throwIO err
                                  { sbvExceptionDescription = "No model is available after Unknown"
                                  , sbvExceptionSent        = Just (T.unpack cmd)
                                  }
                              -- Callers using a timeout inspect other errors directly.
                              | isNothing (timeOutToUse True) = failed reply []
                              | True                          = pure ()
                              where err = solverException reply

                            safeGetLine isFirst h =
                                         let timeOutMsg t | isFirst = "User specified timeout of " ++ T.unpack (showTimeoutValue t) ++ " exceeded"
                                                          | True    = "A multiline complete response wasn't received before " ++ T.unpack (showTimeoutValue t) ++ " exceeded"

                                             -- Carefully grab things as they are ready. But don't block!
                                             collectH handle = reverse <$> coll ""
                                               where coll sofar = do b <- hReady handle
                                                                     if b
                                                                        then hGetChar handle >>= \c -> coll (c:sofar)
                                                                        else pure sofar

                                             -- grab the contents of a handle, and return it trimmed if any
                                             grab handle = do mbCts <- (Just <$> collectH handle) `C.catch` (\(_ :: C.IOException) -> pure Nothing)
                                                              pure $ dropWhile isSpace <$> mbCts

                                         in case timeOutToUse isFirst of
                                              Nothing -> SolverRegular <$> hGetLine h
                                              Just t  -> do r <- Timeout.timeout t (hGetLine h)
                                                            case r of
                                                              Just l  -> pure $ SolverRegular l
                                                              Nothing -> do out <- grab outh
                                                                            err <- grab errh
                                                                            -- in this case, if we have something on out/err pass that back as regular
                                                                            case err `mplus` out of
                                                                              Just x | not (null x) -> pure $ SolverRegular x
                                                                              _                     -> pure $ SolverTimeout (timeOutMsg t)

                            blank ln = case dropWhile isSpace ln of
                                         []      -> True
                                         (';':_) -> True
                                         _       -> False

                            go st sofar = readLine sofar >>= collect st sofar

                            -- A blank or comment-looking line inside a quoted token is data.
                            collect st sofar ln
                              | null sofar, "(error \"" `isPrefixOf` ln = diagnostic False [] ln
                              | not (inQuotedToken st), blank ln        = do debug cfg ["[SKIP] " `alignPlain` T.pack ln]
                                                                             go st sofar
                              | completeSExpr next                      = pure (ln:sofar)
                              | True                                    = go next (ln:sofar)
                              where next = scanReplyLine st ln

                            -- An equation printed inside a diagnostic can itself end
                            -- in "). Keep reading while the outer string is open.
                            diagnostic inside sofar ln
                              | not stillInside || cvcFallback
                              , "\")" `isSuffixOf` ln
                              = pure (ln:sofar)
                              | True
                              = readLine (ln:sofar) >>= diagnostic stillInside (ln:sofar)
                              where stillInside = quotes inside ln
                                    -- CVC can print an unescaped quote in a name on
                                    -- one line, or a truncated source excerpt followed
                                    -- by a closing delimiter on its own line.
                                    cvcFallback = dropWhile isSpace ln == "\")"
                                               || (null sofar && "(error \"Parse Error:" `isPrefixOf` ln)

                            -- Doubled quotes cancel in pairs. Z3 also backslash-escapes
                            -- quotes. CVC prints SMT terms verbatim inside diagnostics,
                            -- so a quote inside an embedded |symbol| does not count.
                            quotes inside []             = inside
                            quotes inside ('\\':'"':cs)  = quotes inside cs
                            quotes inside ('\\':'\\':cs) = quotes inside cs
                            quotes True   ('|':cs)
                              | '|':rest <- dropWhile (/= '|') cs = quotes True rest
                            quotes inside ('"':cs)       = quotes (not inside) cs
                            quotes inside (_:cs)         = quotes inside cs

                            readLine sofar = do
                              result <- safeGetLine (null sofar) outh `C.catch` (\(e :: C.SomeException) -> handleAsync e (pure (SolverException (show e))))
                              case result of
                                SolverRegular   ln -> pure ln
                                SolverException e  -> failed e sofar
                                SolverTimeout   e  -> do
                                  terminateProcess pid -- Do not wait for the process.
                                  C.throwIO (solverException ("Timeout! " ++ e))
                                            { sbvExceptionSent     = T.unpack <$> mbCommand
                                            , sbvExceptionReceived = Just $ unlines (reverse sofar)
                                            , sbvExceptionHint     = if not (verbose cfg)
                                                                     then Just ["Run with 'verbose=True' for further information"]
                                                                     else Nothing
                                            }

                            failed e sofar = do
                              terminateProcess pid
                              C.throwIO (solverException e)
                                        { sbvExceptionSent     = T.unpack <$> mbCommand
                                        , sbvExceptionReceived = Just $ unlines (reverse sofar)
                                        , sbvExceptionHint     = if "hGetLine: end of file" `isInfixOf` e
                                                                 then Just [ "Solver process prematurely ended communication."
                                                                           , ""
                                                                           , "It is likely it was terminated because of a seg-fault."
                                                                           , "Run with 'transcript=Just \"bad.smt2\"' option, and feed"
                                                                           , "the generated \"bad.smt2\" file directly to the solver"
                                                                           , "outside of SBV for further information."
                                                                           ]
                                                                 else Nothing
                                        }

                    -- A rejected command may already have collected the exit status.
                    -- Drain both pipes concurrently so neither can block the other.
                    terminateSolver = do
                      previous <- readIORef stopped
                      case previous of
                        Just result -> pure result
                        Nothing     -> do
                          hClose inh `C.catch` \(_ :: C.IOException) -> pure ()
                          (out, err) <- concurrently (drain outh) (drain errh)
                          ex <- waitForProcess pid
                          let result = (out, err, ex)
                          writeIORef stopped (Just result)
                          pure result
                      where drain h = hGetContents' h `C.catch` \(e :: C.IOException) -> pure (show e)

                    -- A solver can write its diagnostic and exit before the next
                    -- command is flushed. Recover that reply only for its own pipe.
                    failure e out err ex
                      | Just ioe <- C.fromException e
                      , isResourceVanishedError ioe, ioeGetHandle ioe == Just inh
                      = let reply = intercalate "\n" $ dropWhile (not . isPrefixOf "(error ") (lines out)
                            desc  | null reply = "Solver closed its input pipe"
                                  | True       = reply
                            exc   = solverException desc
                        in C.toException exc { sbvExceptionExitCode = Just ex
                                             , sbvExceptionStdOut   = if null reply then Just out else Nothing
                                             , sbvExceptionStdErr   = sbvExceptionStdErr exc `mplus` Just err
                                             }
                      | True = e

                    cleanUp exception = finish exception `C.finally` closeTranscript

                    endSession ex exception = do mapM_ (recordException tr . show) exception
                                                 finalizeTranscript tr ex
                                                 recordEndTime cfg ctx

                    finish maybeForwardedException
                      = do -- Cancel before waiting for EOF, including on timeout and killThread.
                           when (isJust maybeForwardedException) $ terminateProcess pid
                           -- A losing WithAny worker can be cancelled after its
                           -- last reply, while draining the pipes or waiting for exit.
                           (out, err, ex) <- terminateSolver `C.catch` \(e :: C.SomeException) -> do
                             terminateProcess pid
                             code <- waitForProcess pid
                             endSession code (Just e)
                             C.throwIO e

                           msg $   [ "Solver   : " <> T.pack nm
                                   , "Exit code: " <> showText ex
                                   ]
                                <> [ "Std-out  : " <> T.pack (intercalate "\n           " (lines out)) | not (null out)]
                                <> [ "Std-err  : " <> T.pack (intercalate "\n           " (lines err)) | not (null err)]

                           let exception = (\e -> failure e out err ex) <$> maybeForwardedException
                           endSession ex exception

                           case (ex, exception) of
                             (_,           Just forwardedException) -> C.throwIO forwardedException
                             (ExitSuccess, _)                       -> pure ()
                             _                                      -> if ignoreExitCode cfg
                                                                          then msg ["Ignoring non-zero exit code of " <> showText ex <> " per user request!"]
                                                                          else C.throwIO (solverException ("Failed to complete the call to " ++ nm))
                                                                                                      { sbvExceptionStdOut    = Just out
                                                                                                      , sbvExceptionStdErr    = Just err
                                                                                                      , sbvExceptionExitCode  = Just ex
                                                                                                      , sbvExceptionHint      = if not (verbose cfg)
                                                                                                                                then Just ["Run with 'verbose=True' for further information"]
                                                                                                                                else Nothing
                                                                                                      }

                pure (send, writeBatch, ask, getResponseFromSolver, terminateSolver, cleanUp)

      let executeSolver = do let sendAndGetSuccess :: Maybe Int -> T.Text -> IO ()
                                 sendAndGetSuccess mbTimeOut l
                                   -- Backends without query support don't acknowledge commands.
                                   | not (supportsCustomQueries (capabilities (solver cfg)))
                                   = do send mbTimeOut l
                                        debug cfg ["[ISSUE] " `alignPlain` l]
                                   | True
                                   = ask mbTimeOut l >>= checkSuccess l

                                 checkSuccess :: T.Text -> String -> IO ()
                                 checkSuccess l r = case words r of
                                          ["success"] -> debug cfg ["[GOOD] " `alignPlain` l]
                                          _           -> do debug cfg ["[FAIL] " `alignPlain` l]

                                                            let isOption = T.isPrefixOf "(set-option" (T.dropWhile isSpace l)

                                                                reason | isOption = [ "Backend solver reports it does not support this option."
                                                                                    , "Check the spelling, and if correct please report this as a"
                                                                                    , "bug/feature request with the solver!"
                                                                                    ]
                                                                       | True     = [ "Check solver response for further information. If your code is correct,"
                                                                                    , "please report this as an issue either with SBV or the solver itself!"
                                                                                    ]

                                                            -- put a sync point here before we die so we consume everything
                                                            mbExtras <- (Right <$> getResponseFromSolver Nothing defaultLineTO)
                                                                        `C.catch` (\(e :: C.SomeException) -> handleAsync e (pure (Left (show e))))

                                                            -- Ignore any exceptions from last sync, pointless.
                                                            let extras = case mbExtras of
                                                                           Left _   -> []
                                                                           Right xs -> xs

                                                            (outOrig, errOrig, ex) <- terminateSolver
                                                            let out = intercalate "\n" . lines $ outOrig
                                                                err = intercalate "\n" . lines $ errOrig

                                                                exc = (solverException ("Unexpected non-success response from " ++ nm))
                                                                                   { sbvExceptionSent     = Just (T.unpack l)
                                                                                   , sbvExceptionExpected = Just "success"
                                                                                   , sbvExceptionReceived = Just $ r ++ "\n" ++ extras
                                                                                   , sbvExceptionStdOut   = Just out
                                                                                   , sbvExceptionStdErr   = Just err
                                                                                   , sbvExceptionExitCode = Just ex
                                                                                   , sbvExceptionReason   = Just reason
                                                                                   }

                                                            C.throwIO exc

                             -- Mark in the log, mostly.
                             sendAndGetSuccess Nothing "; Automatically generated by SBV. Do not edit."

                             -- First check that the solver supports :print-success
                             let backend = name $ solver cfg
                             if not (supportsCustomQueries (capabilities (solver cfg)))
                                then debug cfg ["** Skipping heart-beat for the solver " <> showText backend]
                                else do r <- ask defaultLineTO heartbeat
                                        case words r of
                                          ["success"]     -> debug cfg ["[GOOD] " <> heartbeat]
                                          ["unsupported"] -> error $ unlines [ ""
                                                                             , "*** Backend solver (" ++  show backend ++ ") does not support the command:"
                                                                             , "***"
                                                                             , "***     (set-option :print-success true)"
                                                                             , "***"
                                                                             , "*** SBV relies on this feature to coordinate communication!"
                                                                             , "*** Please request this as a feature!"
                                                                             ]
                                          _               -> error $ unlines [ ""
                                                                             , "*** Data.SBV: Failed to initiate contact with the solver!"
                                                                             , "***"
                                                                             , "***   Sent    : " ++ T.unpack heartbeat
                                                                             , "***   Expected: success"
                                                                             , "***   Received: " ++ r
                                                                             , "***"
                                                                             , "*** Try running in debug mode for further information."
                                                                             ]

                             -- For push/pop support, we require :global-declarations to be true. But not all solvers
                             -- support this. Issue it if supported. (If not, we'll reject pop calls.)
                             if not (supportsGlobalDecls (capabilities (solver cfg)))
                                then debug cfg [ "** Backend solver " <> showText backend <> " does not support global decls."
                                               , "** Some incremental calls, such as pop, will be limited."
                                               ]
                                else sendAndGetSuccess Nothing "(set-option :global-declarations true)"

                             -- Options have their own timeout. Keep the original send/receive
                             -- order for transcripts and send individually without acknowledgments
                             -- on backends that don't support custom queries.
                             let commands = mergeSExpr (T.lines pgm)
                                 single   = sendAndGetSuccess Nothing
                                 maxBatch = 512

                                 -- Pair each response with the original, unprocessed command.
                                 flush []      = pure ()
                                 flush pending = do
                                   let batch = reverse pending
                                   writeBatch (map snd batch)
                                   mapM_ (\(l, _) -> getResponseFromSolver (Just l) Nothing >>= checkSuccess l) batch

                                 -- Fit the entire write in even a minimum-size POSIX pipe
                                 -- (512 bytes), so a long diagnostic on the first command
                                 -- cannot deadlock the writer. Allow two bytes for CRLF.
                                 submit _ pending [] = flush pending
                                 submit room pending (l:ls)
                                   | any (`T.isPrefixOf` l) ["(declare-fun ", "(define-fun ", "(assert "]
                                   , T.compareLength l maxBatch /= GT
                                   , size <= maxBatch, T.all (\c -> isAscii c && c /= '\n' && c /= '\r') line
                                   = if size <= room
                                        then submit (room - size) ((l, line) : pending) ls
                                        else flush pending >> submit (maxBatch - size) [(l, line)] ls
                                   | True = flush pending >> single l >> submit maxBatch [] ls
                                   where line = clean l
                                         size = T.length line + 2

                             if isNothing (transcript cfg) && supportsCustomQueries (capabilities (solver cfg))
                                then submit maxBatch [] commands
                                else mapM_ single commands

                             -- The program we just sent accounts for everything we know of so far
                             pInfo <- readIORef (rProgInfo ctx)

                             nextNode <- readIORef (rctr ctx)

                             -- Prepare the query context and ship it off
                             let qs = QueryState { queryAsk                 = ask
                                                 , querySend                = send
                                                 , queryRetrieveResponse    = getResponseFromSolver Nothing
                                                 , queryLog                 = logQuery
                                                 , queryConfig              = cfg
                                                 , queryTerminate           = cleanUp
                                                 , queryTimeOutValue        = Nothing
                                                 , queryAssertionStackDepth = 0
                                                 , queryObjectives          = []
                                                 , queryDeclAssertions      = []
                                                 , queryNextNode            = nextNode
                                                 , queryDefinitionsSent     = length (progDefinitions pInfo)
                                                 }
                                 qsp = rQueryState ctx

                             mbQS <- readIORef qsp

                             case mbQS of
                               Nothing -> writeIORef qsp (Just qs)
                               Just _  -> error $ unlines [ ""
                                                          , "Data.SBV: Impossible happened, query-state was already set."
                                                          , "Please report this as a bug!"
                                                          ]

                             -- off we go!
                             continuation ctx

      -- Until the query is registered we own the process. From that point
      -- executeQuery calls queryTerminate on both success and failure.
      restore (startTranscript tr cfg >> executeSolver) `C.catch` \e -> do
        qs <- readIORef (rQueryState ctx)
        when (isNothing qs) $ cleanUp (Just e)
        C.throwIO e

-- We should not be catching/processing asynchronous exceptions.
-- See http://github.com/LeventErkok/sbv/issues/410
handleAsync :: C.SomeException -> IO a -> IO a
handleAsync e cont
  | isAsynchronous = C.throwIO e
  | True           = cont
  where -- Stealing this definition from the asynchronous exceptions package to reduce dependencies
        isAsynchronous :: Bool
        isAsynchronous = isJust (C.fromException e :: Maybe C.AsyncException) || isJust (C.fromException e :: Maybe C.SomeAsyncException)
