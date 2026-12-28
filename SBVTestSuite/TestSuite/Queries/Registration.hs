-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Queries.Registration
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Registration and function discovery during incremental solver interaction.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Queries.Registration (tests) where

import Control.Concurrent (forkFinally, killThread, newEmptyMVar, putMVar, takeMVar, threadDelay)
import Control.Monad (forM_, when)
import Control.Monad.Reader (ReaderT(..), runReaderT)
import qualified Control.Exception as C
import Data.List (isInfixOf, isPrefixOf, sort)
import Data.Maybe (fromMaybe)
import Data.Proxy
import qualified Data.Text as T
import GHC.Clock (getMonotonicTimeNSec)
import System.Directory (getFileSize, renameFile)
import System.FilePath ((</>))
import qualified System.Info as System (os)
import System.IO.Temp (withSystemTempDirectory)
import qualified System.Timeout as Timeout

import Data.SBV.Control
import qualified Data.SBV.Maybe as M
import qualified Data.SBV.Tuple as Tuple
import qualified Data.SBV.Trans as Trans
import Data.SBV.Internals ( SolverCapabilities(..), unSBV, sbvToSV, QueryT(..), SMTModel(..), SExpr(..), parseSExpr, parseSExprFunction, formatFunctionResponse
                          , sendRequestToSolver, sendStringToSolver, retrieveResponseFromSolver)
import Utils.SBVTestFramework hiding (sRNE, sRNA, sRTP, sRTN, sRTZ)

-- | A rational field must be declared before the containing datatype.
newtype RationalBox = RationalBox Rational deriving (Eq, Show)

-- | An empty datatype represents an uninterpreted solver sort.
data RegistrationSort

data Direction = RNE | RNA | RTP | RTN | RTZ deriving (Eq, Show)

mkSymbolic [''RationalBox, ''RegistrationSort, ''Direction]

tests :: TestTree
tests = testGroup "Queries.Registration"
  [ testGroup "rationals"
      [ rationalTest "automatic"                 False False
      , rationalTest "registered before query"   True  False
      , rationalTest "registered inside query"   False True
      , rationalTest "registered in both phases" True  True
      ]
  , testCase "rational function first used in query" $ do
      let half :: SInteger -> SRational
          half = smtFunction "registration.half" $ \n -> ite (n .== 1) (1/2) (2/3)
      result <- runSMT $ query $ do
        n <- freshVar @Integer "n"
        constrain $ n .== 1
        v <- freshVar_ @Rational
        constrain $ v .== half n
        ensureSat
        getValue v
      result == 1 % 2 @? "Expected a rational result from a query-mode definition"
  , testCase "nested rational types first used in query" $ do
      result <- runSMT $ query $ do
        x <- freshVar @(RationalBox, [Rational]) "x"
        let expected = (RationalBox (1 % 2), [2 % 3])
        constrain $ x .== literal expected
        ensureSat
        getValue x
      result == (RationalBox (1 % 2), [2 % 3]) @? "Expected nested rational values"
  , testCase "explicit nested type registration inside query" $ do
      result <- runSMT $ query $ do
        registerType (Proxy @(RationalBox, [Rational]))
        registerType (Proxy @(RationalBox, [Rational]))
        ensureSat
        x <- freshVar @(RationalBox, [Rational]) "x"
        constrain $ x .== literal (RationalBox (1 % 2), [2 % 3])
        ensureSat
        getValue x
      result == (RationalBox (1 % 2), [2 % 3]) @? "Explicit registration must reach the solver"
  , testCase "explicit uninterpreted sort registration inside query" $ do
      result <- runSMT $ query $ do
        registerType (Proxy @RegistrationSort)
        registerType (Proxy @RegistrationSort)
        ensureSat
        x <- freshVar @RegistrationSort "x"
        y <- freshVar_ @RegistrationSort
        constrain $ x ./= y
        checkSat
      result == Sat @? "Explicit registration must declare an uninterpreted sort exactly once"
  , testCase "quantified function first used in query" $ do
      result <- runSMT $ query $ do
        let f = uninterpret "registration.quantified" :: SInteger -> SInteger
        constrain $ \(Forall (x :: SInteger)) -> f x .== f x
        checkSat
      result == Sat @? "Quantified uses must register their functions automatically"
  , testGroup "function discovery" $ map discoveryTests [("z3", z3), ("cvc5", cvc5)]
  , goldenString "solverEnumeration" $ pure $ unlines $ map show [minBound .. maxBound :: Solver]
  , testGroup "query sObserve"
      [ testCase nm $ do
          (v, obs) <- runSMTWith cfg $ do
            x <- sInteger "x"
            query $ do
              Trans.sObserve "product" (unSBV (x * 7))
              constrain $ x * 7 .== 21
              ensureSat
              (,) <$> getValue x <*> getObservables
          v == 3 && (fromCV @Integer <$> lookup (T.pack "product") obs) == Just 21 @? show (v, obs)
      | (nm, cfg) <- [("z3", z3), ("cvc5", cvc5)]]
  , testCase "direction with floating point" $ do
      r <- runSMTWith cvc5 $ do
        d <- free @Direction "d"
        x <- sFloat "x"
        m <- free @RoundingMode "m"
        constrain $ d .== literal RNE .&& x + 1 .== 2 .&& m .== literal RoundTowardZero
        query $ ensureSat >> ((,) <$> getValue d <*> getValue m)
      show r == show (RNE, RoundTowardZero) @? show r
  , testGroup "reserved SMT names"
      [ testCase n $ expectSBVError ["reserved"] $ sat $ (uninterpret n :: SInteger) .== 1
      | n <- ["true", "false", "Int", "String", "Array", "Seq", "Set", "RegLan", "SBVTuple2", "|true|"]]
  , testGroup "theory symbol"
      [ testCase n $ expectSBVError ["reserved", n] $ satWith z3 $ do
          setLogic QF_UFLIA
          let f = uninterpret n :: SInteger -> SInteger
          pure (f 1 .== 42) :: Symbolic SBool
      | n <- ["and", "distinct", "not", "+", "bvadd", "|bvadd|", "str.len"]]
  , testCase "theory symbol as constant" $ expectSBVError ["reserved", "bvadd"] $
      satWith cvc5 $ (uninterpret "bvadd" :: SInteger) .== 1
  , testCase "theory symbol as observable" $ do
      r <- sat $ \(x :: SInteger) -> observe "bvadd" x .== 2
      getModelValue "bvadd" r == Just (2 :: Integer) @? show r
  , solverCancellation
  , floatingPointLogic
  , recursiveLogic
  , queryModelReads
  , testGroup "modelSymbols" [modelSymbols "z3" z3, modelSymbols "cvc5" cvc5]
  , goldenVsStringShow "roundingModeFunction" $ satWith cvc5 $ do
      setLogic Logic_ALL
      let f = uninterpret "f" :: SRoundingMode -> SWord8
      pure @Symbolic $ f sRoundNearestTiesToEven .== 1 .&& f sRoundTowardZero .== 2
  , testCase "numeric assumption labels" $ do
      -- Z3 includes the named assertion in get-unsat-assumptions.
      (result, used) <- runSMT $ do
        setOption $ ProduceUnsatCores True
        setOption $ ProduceUnsatAssumptions True
        x <- sInteger "x"
        namedConstraint "-1" $ x .< 0
        query $ checkSatAssumingWithUnsatisfiableSet [x .> 1]
      result == Unsat && fmap length used == Just 1 @? show (result, used)
  , testCase "rounding names in function bodies" $ do
      let body = "(lambda ((x Direction)) (ite (= x RNE) roundTowardZero roundNearestTiesToEven))"
      case parseSExpr body of
        Left err -> assertFailure err
        Right e  -> do
          let rendered = formatFunctionResponse e body "f" True Nothing
          rendered == "f x = ite (x == RNE) RoundTowardZero RoundNearestTiesToEven" @? rendered
  , testCase "reject a different numeric name" $ do
      let change cmd | T.pack "(get-value " `T.isPrefixOf` cmd = T.pack "(get-value (|-1|))"
                     | True                                    = cmd
          cfg = z3{solver = (solver z3){preprocess = change}}
      result <- C.try $ satWith cfg $ sAnd [uninterpret n .== (42 :: SInteger) | n <- ["-01", "-1"]]
      case result of
        Left e  -> "Expected a binding for" `isInfixOf` show (e :: SBVException) @? show e
        Right m -> assertFailure $ "Accepted a mismatched name: " ++ show m
  , testGroup "large input model" [largeModel "z3" z3, largeModel "cvc5" cvc5]
  , goldenString "queryTableNames" $ do
      let check cfg = runSMTWith cfg $ do
            i <- sInteger "i"
            let f = uninterpret "table0" :: SInteger -> SInteger
                a = uninterpret "table0_initializer" :: SBool
                b = uninterpret "|table0_initializer_0|" :: SBool
                t = select [10, 20, 30 :: SInteger] 0 i
            constrain $ i .== 1 .&& f i .== 99 .&& sNot a .&& sNot b .&& t .> 0
            query $ do
              push 1
              ensureSat
              pop 1
              ensureSat
              (,,,) <$> getValue t <*> getValue (f i) <*> getValue a <*> getValue b
      unlines <$> mapM (fmap show . check) [z3, cvc5]
  , testGroup "soft constraints"
      [ testCase "cvc5 before query" $ expectSBVError ["CVC5", "does not support soft constraints"] $
          runSMTWith cvc5 $ do x <- sBool "x"
                               softConstrain x
                               query checkSat
      , testCase "cvc5 in query" $ expectSBVError ["CVC5", "does not support soft constraints"] $
          runSMTWith cvc5 $ do x <- sBool "x"
                               query $ softConstrain x >> checkSat
      , testCase "z3 honors both phases" $ do
          result <- runSMT $ do
            x <- sBool "x"
            y <- sBool "y"
            softConstrain x
            query $ do softConstrain y
                       ensureSat
                       (,) <$> getValue x <*> getValue y
          result == (True, True) @? show result
      ]
  , transcriptFiles
  , testCase "transcript stays open and flushes during a query" $ withSystemTempDirectory "sbv-transcript" $ \dir -> do
      let path = dir </> "session.smt2"
          -- Renaming an open file on POSIX detects reopening by name
          -- without relying on timings. Windows can deny the rename.
          active = if System.os == "mingw32" then path else dir </> "active.smt2"
      runSMTWith z3{transcript = Just path} $ query $ do
        io $ when (path /= active) (renameFile path active)
        initial <- io $ getFileSize active
        queryDebug [T.pack "live transcript"]
        logged <- io $ getFileSize active
        ensureSat
        checked <- io $ getFileSize active
        io $ initial > 0 && logged > initial && checked > logged @? "Transcript entries must be visible immediately"
      contents <- readFile active
      forM_ ["live transcript", "(check-sat)", "Received: sat", "Finished at", "Exit code: ExitSuccess"] $ \entry ->
        entry `isInfixOf` contents @? ("Missing transcript entry " ++ entry)
  , goldenString "queryTranscriptEnd" $ withSystemTempDirectory "sbv-transcript" $ \dir -> do
      let traceEnd scenario action = do
            let path = dir </> scenario
            _ <- action z3{transcript = Just path}
            entries <- lines <$> readFile path
            pure $ scenario : [event | line <- entries, (prefix, event) <- events, prefix `isPrefixOf` line]
          events = [(";;; SBV: Caught an exception", "exception"), (";;; SBV: Finished at", "finished"), (";;; Exit code:", "exit code")]
      normal <- traceEnd "normal" $ \cfg -> runSMTWith cfg $ query ensureSat
      setup <- traceEnd "setup exception" $ \cfg -> expectSBVError ["deliberate setup failure"] $
                 runSMTWith cfg{solver = (solver cfg){preprocess = const (error "deliberate setup failure")}} $ query ensureSat
      failed <- traceEnd "query exception" $ \cfg -> expectSBVError ["deliberate failure"] $
                  runSMTWith cfg $ query $ ensureSat >> io (C.throwIO (C.ErrorCall "deliberate failure"))
      exited <- traceEnd "solver exit" $ \cfg -> do
        -- Depending on when Z3 exits we can see EOF or a broken pipe.
        result <- C.try @C.SomeException $ runSMTWith cfg $ query $ sendStringToSolver "(exit)" >> checkSat
        case result of
          Left e | Just (_ :: C.SomeAsyncException) <- C.fromException e -> C.throwIO e
                 | True -> pure ()
          Right r -> assertFailure $ "Unexpected result after solver exit: " ++ show r
      pure $ unlines (normal ++ setup ++ failed ++ exited)
  , goldenString "queryModelRequests" $ withSystemTempDirectory "sbv-model" $ \dir -> do
      let logFile = dir </> "solver.smt2"
      runSMTWith z3{transcript = Just logFile} $ do
        _ <- sWord8s ["w" ++ show i | i <- [1..8 :: Int]]
        query $ do
          ensureSat
          m <- getModel
          t <- timeout 2000000 getModel
          io $ modelAssocs m == modelAssocs t @? "Timed and untimed reads disagree"
      commands <- lines <$> readFile logFile
      not (any (isInfixOf "[getValue]") commands) @? "Model extraction translated a temporary expression"
      pure $ unlines $ filter (isPrefixOf "(get-value") commands
  , testGroup "malformed model reply"
      [ badModel "missing binding" "s0 s1 s2 s3 s4 s5 s6"
      , badModel "swapped bindings" "s1 s0 s2 s3 s4 s5 s6 s7"
      ]
  , queryUnsatReads
  , queryRawChecks
  , querySMTQuoting
  , testGroup "initial commands" [initialCommands "z3" z3, initialCommands "cvc5" cvc5]
  , testCase "solver numerals" $ do
      let number tok n width = case parseSExpr tok of
            Right (ENum v) -> v == (n, width, False) @? show (tok, v)
            other          -> assertFailure $ show (tok, other)
      number "#b000101" 5 (Just 6)
      number "0b0000" 0 (Just 4)
      number "#x00Fe" 254 (Just 16)
      number ("#b" ++ replicate 64 '1') 18446744073709551615 (Just 64)
      number ("#b1" ++ replicate 64 '0') 18446744073709551616 (Just 65)
      number "#xffffffffffffffff" 18446744073709551615 (Just 64)
      number "#x10000000000000000" 18446744073709551616 (Just 68)
      number "9999999999999999999" 9999999999999999999 Nothing
      number "18446744073709551616" 18446744073709551616 Nothing
      number ("#b1" ++ replicate 256 '0') (2 ^ (256 :: Int)) (Just 257)
      number "bv123" 123 Nothing
      number "-123456789012345678901234567890" (-123456789012345678901234567890) Nothing
      forM_ ["#x", "#b", "0b", "#x1g", "#b012", "0b2", "1-2", "#b" ++ replicate 64 '1' ++ "2"] $ \tok ->
        case parseSExpr tok of
          Left{}  -> pure ()
          Right v -> assertFailure $ show (tok, v)
  , goldenString "queryTimeoutUnits" $ withSystemTempDirectory "sbv-timeout" $ \dir -> do
      let logFile = dir </> "verbose.log"
      runSMTWith z3{verbose = True, redirectVerbose = Just logFile} $ query $
        forM_ [250000, 250001, 500000, 1000000] $ \us -> timeout us ensureSat
      unlines . filter (isPrefixOf "[SEND, TimeOut: ") . lines <$> readFile logFile
  , queryAbducts
  , queryNames
  , queryContexts
  , tableTests
  , fallbackTests
  ]

-- A transcript belongs to one solver session and must be replayable.
transcriptFiles :: TestTree
transcriptFiles = testGroup "transcript files"
  [ testCase "verbose output needs a separate file" $ withSystemTempDirectory "sbv-logs" $ \dir -> do
      let path = dir </> "session.smt2"
          cfg = z3{verbose = True, redirectVerbose = Just path, transcript = Just path}
          count :: SInteger -> SInteger
          count = smtFunction "count" $ \x -> ite (x .<= 0) 0 (1 + count (x - 1))
          run cfg' = runSMTWith cfg' $ do
            x <- sInteger "x"
            constrain $ x .== 2
            query $ do constrain $ count x .== 2
                       ensureSat
      writeFile path "untouched"
      expectSBVError ["redirectVerbose", "transcript"] (run cfg)
      original <- readFile path
      original == "untouched" @? "Rejected configuration changed the log"
      run cfg{redirectVerbose = Just (dir </> "verbose.log")}
      complete path
  , testCase "concurrent queries" $ withSystemTempDirectory "sbv-queries" $ \dir -> do
      let path = dir </> "session.smt2"
      results <- satConcurrentWithAll z3{transcript = Just path} [pure (), pure ()] sTrue
      [modelExists r | (_, _, r) <- results] == [True, True] @? show results
      mapM_ complete [path, dir </> "session_2.smt2"]
  , testCase "WithAny closes cancelled transcripts before returning" $ withSystemTempDirectory "sbv-any" $ \dir -> do
      let path = dir </> "session.smt2"
      -- Keep the cancelled query in cleanup long enough to expose an early return.
      race z3{transcript = Just path} (threadDelay 100000)
      entries <- lines <$> readFile (dir </> "session_2.smt2")
      forM_ [";;; SBV: Caught an exception", ";;; SBV: Finished at", ";;; Exit code:"] $ \prefix ->
        length (filter (prefix `isPrefixOf`) entries) == 1 @? ("Expected one " ++ prefix)
      complete path
  , testCase "WithAny skips waiting for cleanup without transcripts" $ do
      release <- newEmptyMVar
      result <- Timeout.timeout 5000000 (race z3 (takeMVar release)) `C.finally` putMVar release ()
      result == Just () @? "WithAny waited for the cancelled query"
  , testCase "concurrent solvers preserve explicit names" $ withSystemTempDirectory "sbv-solvers" $ \dir -> do
      let cfg file = z3{transcript = Just (dir </> file)}
      results <- proveWithAll (map cfg ["proof.smt2", "proof.smt2", "proof_2.smt2"]) sTrue
      length [() | (_, _, ThmResult Unsatisfiable{}) <- results] == 3 @? show results
      mapM_ (complete . (dir </>)) ["proof.smt2", "proof_2.smt2", "proof_3.smt2"]
  ]
  where race cfg cleanup = do
          ready <- newEmptyMVar
          let winner = io $ takeMVar ready
              loser  = io $ (putMVar ready () >> threadDelay 10000000) `C.onException` cleanup
          (_, _, result) <- satConcurrentWithAny cfg [winner, loser] sTrue
          modelExists result @? show result
        complete path = do
          entries <- lines <$> readFile path
          forM_ [";;; SBV: Starting at", "(check-sat)", ";;; SBV: Finished at", ";;; Exit code: ExitSuccess"] $ \prefix ->
            length (filter (prefix `isPrefixOf`) entries) == 1 @? ("Expected one " ++ prefix ++ " in " ++ path)

-- Stop answering at check-sat. The sleep bounds even a failed cancellation
-- and exec makes the sleeping process itself the one SBV must terminate.
solverCancellation :: TestTree
solverCancellation = testGroup "solver cancellation"
  [ testCase "sat timeout"   $ timesOut $ satWith   cfg sTrue
  , testCase "prove timeout" $ timesOut $ proveWith cfg sTrue
  , testCase "timeout during solver setup" $
      timesOut $ satWith cfg{solver = (solver cfg){options = const ["-c", "exec sleep 4"]}} sTrue
  , testCase "timeout during solver shutdown" $ withSystemTempDirectory "sbv-shutdown" $ \dir -> do
      -- Answer the query, then keep the pipes open after SBV closes stdin.
      let path = dir </> "shutdown.smt2"
          slowExit = "while read -r cmd; do case \"$cmd\" in '(check-sat)'*) echo sat;; *) echo success;; esac; done; exec sleep 4"
          slow = cfg{transcript = Just path, solver = (solver cfg){options = const ["-c", slowExit]}}
      timesOut $ runSMTWith slow $ query ensureSat
      entries <- lines <$> readFile path
      any (isInfixOf "[RECV] sat") entries @? "Expected a reply before cancellation"
      forM_ [";;; SBV: Caught an exception", ";;; SBV: Finished at", ";;; Exit code:"] $ \prefix ->
        length (filter (prefix `isPrefixOf`) entries) == 1 @? ("Expected one " ++ prefix)
  , testCase "killThread" $ do
      ready <- newEmptyMVar
      done  <- newEmptyMVar
      let action = runSMTWith cfg $ query $ do
            sendStringToSolver "(check-sat)"
            io $ putMVar ready ()
            retrieveResponseFromSolver "check" Nothing
      tid <- forkFinally action (putMVar done)
      started <- Timeout.timeout 2000000 (takeMVar ready)
      started == Just () @? "Solver did not reach check-sat"
      result <- Timeout.timeout 2000000 (killThread tid >> takeMVar done)
      case result of
        Just (Left e)  -> C.fromException e == Just C.ThreadKilled @? show e
        Just (Right r) -> assertFailure $ "Unexpected solver reply: " ++ show r
        Nothing        -> assertFailure "Cancellation waited for the solver"
  ]
  where cfg    = z3{solver = (solver z3){executable = "sh", options = const ["-c", script]}}
        script = "while read -r cmd; do case \"$cmd\" in '(check-sat)'*) exec sleep 4;; *) echo success;; esac; done"
        timesOut action = do
          start  <- getMonotonicTimeNSec
          result <- Timeout.timeout 500000 action
          end    <- getMonotonicTimeNSec
          case result of
            Nothing -> end - start < 2000000000 @? "Cancellation waited for the solver"
            Just{}  -> assertFailure "Expected a timeout"

modelSymbols :: String -> SMTConfig -> TestTree
modelSymbols nm cfg = testGroup nm
  [ testCase "rounding abbreviations as constructors" $ do
      let ds = [RNE, RNA, RTP, RTN, RTZ]
      result <- runSMTWith cfg $ do
        xs <- mapM (const (free_ @Direction)) ds
        forM_ (zip xs ds) $ \(x, d) -> constrain $ x .== literal d
        query $ ensureSat >> mapM getValue xs
      result == ds @? show result
  , testCase "rounding modes" $ do
      let modes = [minBound .. maxBound :: RoundingMode]
      result <- runSMTWith cfg $ do
        xs <- mapM (const (free_ @RoundingMode)) modes
        forM_ (zip xs modes) $ \(x, mode) -> constrain $ x .== literal mode
        query $ ensureSat >> mapM getValue xs
      show result == show modes @? show result
  , testCase "numeric constant names" $ do
      let names = ["-1", "-01", "bv123"]
      r <- satWith cfg $ sAnd [uninterpret n .== literal i | (n, i) <- zip names [41..43 :: Integer]]
      map (`getModelValue` r) names == map Just [41..43 :: Integer] @? show r
  , testCase "numeric unsat core labels" $ do
      core <- runSMTWith cfg $ do
        setOption $ ProduceUnsatCores True
        x <- sInteger "x"
        namedConstraint "-01"   $ x .>= 1
        namedConstraint "-1"    $ x .<= 1
        namedConstraint "bv123" $ x ./= 1
        query $ checkSat >> getUnsatCore
      sort core == ["-01", "-1", "bv123"] @? show core
  , testCase "numeric assignment labels" $ do
      let labels = ["-01", "-1", "bv123"]
      assignments <- runSMTWith cfg $ do
        setOption $ ProduceAssignments True
        x <- sInteger "x"
        forM_ (zip labels [1..]) $ \(labelName, i) -> namedConstraint labelName $ x .< literal i
        query $ ensureSat >> getAssignment
      all (\n -> lookup n assignments == Just True) labels @? show assignments
  , testCase "numeric function name" $ do
      let f = uninterpret "-1" :: SInteger -> SInteger
      (result, model) <- runSMTWith cfg $ do
        constrain $ f 3 .== 42
        query $ ensureSat >> (,) <$> getFunction f <*> getModel
      case result of
        Right (rows, def) -> fromMaybe def (lookup 3 rows) == 42 @? show result
        Left{}            -> assertFailure $ show result
      map fst (modelUIFuns model) == ["-1"] @? show model
  ]

initialCommands :: String -> SMTConfig -> TestTree
initialCommands nm cfg = testGroup nm
  [ testCase "error points at the failed declaration" $ do
      let backend = solver cfg
          target  = "(declare-fun s5 "
          change cmd | T.pack target `T.isPrefixOf` cmd = T.pack "(assert missing)"
                     | True                             = preprocess backend cmd
      result <- C.try $ runSMTWith cfg{solver = backend{preprocess = change}} $ do
        _ <- sIntegers ["v" ++ show i | i <- [1..32 :: Int]]
        query ensureSat
      case result of
        Left e   -> do sbvExceptionDescription e == "Unexpected solver error" @? show e
                       maybe False (isPrefixOf target) (sbvExceptionSent e) @? show e
        Right () -> assertFailure "A failed declaration went unnoticed"
  , testCase "long command between short ones" $ do
      let val = concat (replicate 200 "a;(b)\"")
      r <- runSMTWith cfg $ do
        x <- sString "x"
        xs <- sIntegers ["v" ++ show i | i <- [1..128 :: Int]]
        constrain $ x .== literal val
        forM_ (zip xs [1..]) $ \(v, i) -> constrain $ v .== literal i
        query $ ensureSat >> (,) <$> getValue x <*> getValue (last xs)
      r == (val, 128) @? show r
  ]

-- Interleave constraints with declarations so that input positions and SV
-- indices differ. Check both the public model and the validation bindings.
largeModel :: String -> SMTConfig -> TestTree
largeModel nm cfg = testCase nm $ do
  let values = [-68 .. 68] :: [Integer]
      key i  = "input " ++ show i
  m <- runSMTWith cfg{validateModel = True} $ do
    b <- sBool "flag"
    w <- sWord8 "word"
    forM_ values $ \i -> do
      x <- sInteger (key i)
      constrain $ x .== literal i
    s <- sString "text"
    constrain $ b .&& w .== 255 .&& s .== literal "end"
    query $ ensureSat >> getModel
  let assocs = modelAssocs m
      xs     = take (length values) (drop 2 assocs)
  map fst xs == map key values @? show m
  map (fromCV @Integer . snd) xs == values @? show m
  (fromCV @Bool   <$> lookup "flag" assocs) == Just True  @? show m
  (fromCV @Word8  <$> lookup "word" assocs) == Just 255   @? show m
  (fromCV @String <$> lookup "text" assocs) == Just "end" @? show m
  (map snd <$> modelBindings m) == Just (map snd assocs) @? show m

-- Change the request on the wire so the reply disagrees with the inputs
-- SBV expects. A positional zip alone would silently accept either reply.
badModel :: String -> String -> TestTree
badModel nm names = testCase nm $ do
  let change cmd | T.pack "(get-value " `T.isPrefixOf` cmd = T.pack $ "(get-value (" ++ names ++ "))"
                 | True                                    = cmd
      cfg = z3{solver = (solver z3){preprocess = change}}
  result <- C.try $ runSMTWith cfg $ do
    _ <- sWord8s ["w" ++ show i | i <- [1..8 :: Int]]
    query $ ensureSat >> getModel
  case result of
    Left e  -> sbvExceptionExpected e == Just "one binding per input in request order" @? show e
    Right m -> assertFailure $ "Accepted a mismatched model: " ++ show m

-- Keep the problematic commands inside the query timeout. A truncated
-- command and a misread reply both leave SBV waiting for another line.
querySMTQuoting :: TestTree
querySMTQuoting = testGroup "querySMTQuoting"
  [ forSolver "z3"   z3
  , forSolver "cvc5" cvc5
  , goldenString "querySMTQuoting_commands" $ do
      let cmd = "(assert\t(= |x\";(\t| ; ignore \" | )\n\"a\"\";|\tb\")) ; end"
      pure $ show (preprocess (solver cvc5) (T.pack cmd)) ++ "\n"
  , testCase "multiline reply" $ do
      -- Only the first semicolon starts a comment.
      let body = "((|f\"1\n;name| \"a;\"\"b\n; )\nend\"))"
      reply <- runSMTWith rawZ3 $ query $ timeout 3000000 $ do
        r <- replyWith ("; comment \" ( |\n" ++ body)
        ensureSat
        pure r
      reply == body @? show reply
      case parseSExpr reply of
        Right (EApp [EApp [ECon symbolName, ECon str]]) -> do
          symbolName == "|f\"1\n;name|" @? show symbolName
          str == "\"a;\"b\n; )\nend\"" @? show str
        other -> assertFailure $ show other
  , multilineError "multiline solver error" "first line\n; last line"
  , multilineError "escaped quote before a parenthesis" "first line\nnear \\\")\n; last line"
  , multilineError "doubled quote before a parenthesis" "near \"\")\n; last line"
  , testCase "Z3 error with a backslash-escaped quote" $
      expectSolverError "unknown constant" $ runSMT $ query $
        sendRequestToSolver "(assert |x\"y|)"
  , testCase "broken pipe preserves diagnostic" $
      expectSolverError "Type 2: String" $ runSMTWith cvc5 $ query $ do
        sendStringToSolver "(assert (= 1 \"a\"))"
        io $ threadDelay 100000
        checkSat
  , testCase "query IO failure preserves diagnostic" $ do
      result <- C.try @C.IOException $ runSMT $ query $ io $ ioError (userError "query failed")
      case result of
        Left e   -> "query failed" `isInfixOf` show e @? show e
        Right () -> assertFailure "Expected a query IO error"
  , cvcErrors "cvc5" cvc5
  ]
  where -- Outside strict mode Z3 echoes the contents verbatim, so we can
        -- supply a particular reply without depending on solver formatting.
        rawZ3          = z3{smtLib2Compliant = False}
        replyWith body = sendRequestToSolver ("(echo \"" ++ concatMap escape body ++ "\")")
        escape '"'     = "\"\""
        escape c       = [c]

        multilineError nm msg = testCase nm $ do
          result <- C.try $ runSMTWith rawZ3 $ query $ replyWith ("(error \"" ++ msg ++ "\")")
          case result of
            Left e  -> sbvExceptionStdErr e == Just msg @? show e
            Right r -> assertFailure $ "Expected a solver error, received " ++ show r

        -- CVC can exit on a parse error. Read the diagnostic directly,
        -- since a subsequent check-sat can race with the solver's exit.
        cvcErrors nm cfg = testGroup (nm ++ " errors")
          [ testCase "equation inside a multiline error" $
              expectSolverError "Type 2: String" $ runSMTWith cfg $ query $
                sendRequestToSolver "(assert (= 1 \"a\"))"
          , testCase "quoted symbol inside the equation" $
              expectSolverError "Type 2: String" $ runSMTWith cfg $ query $ do
                _ <- sendRequestToSolver "(declare-fun |x\"y| () Int)"
                sendRequestToSolver "(assert (= |x\"y| \"a\"))"
          , testCase "quoted symbol on the final line" $
              expectSolverError "in term" $ runSMTWith cfg $ query $ do
                _ <- sendRequestToSolver "(declare-fun |f\"g| (Int) Bool)"
                sendRequestToSolver "(assert (|f\"g| \"a\"))"
          , testCase "unescaped quote in a name" $
              expectSolverError "x\"y" $ runSMTWith cfg $ query $
                sendRequestToSolver "(assert |x\"y|)"
          ]

        -- A misread diagnostic costs a full five-second continuation timeout.
        expectSolverError fragment action = do
          result <- Timeout.timeout 3000000 (C.try action)
          case result of
            Nothing        -> assertFailure "Timed out waiting for a solver error"
            Just (Right _) -> assertFailure "Expected a solver error"
            Just (Left e)  -> do
              sbvExceptionDescription e == "Unexpected solver error" @? show e
              maybe False (isInfixOf fragment) (sbvExceptionStdErr e) @? show e

        forSolver nm cfg = testGroup nm
          [ testCase "quote in a model name" $ do
              m <- runSMTWith cfg $ do
                constrain $ (uninterpret "f\"" :: SInteger) .== 42
                query $ timeout 3000000 $ ensureSat >> getModel
              (fromCV @Integer <$> lookup "f\"" (modelAssocs m)) == Just 42 @? show m
          , testCase "quote in an unsat core" $ do
              core <- runSMTWith cfg $ do
                setOption $ ProduceUnsatCores True
                x <- sInteger "x"
                namedConstraint "c\"1" $ x .> 0
                namedConstraint "other" $ x .< 0
                query $ timeout 3000000 $ checkSat >> getUnsatCore
              sort core == ["c\"1", "other"] @? show core
          , testCase "semicolon in a string" $ do
              let str = "a;\"|b("
              value <- runSMTWith cfg $ do
                setLogic Logic_ALL
                s <- sString "s"
                query $ timeout 3000000 $ do
                  constrain $ s .== literal str
                  ensureSat
                  getValue s
              value == str @? show value
          , testCase "semicolon in a symbol" $ do
              m <- runSMTWith cfg $ do
                setLogic Logic_ALL
                query $ timeout 3000000 $ do
                  constrain $ (uninterpret "n;(" :: SInteger) .== 17
                  ensureSat
                  getModel
              (fromCV @Integer <$> lookup "n;(" (modelAssocs m)) == Just 17 @? show m
          ]

floatingPointLogic :: TestTree
floatingPointLogic = testGroup "floatingPointLogic"
  [ testCase "array" $ assertIsSat $ \(x :: SFloat) (a :: SArray Word8 Word8) ->
      x .== 2 .&& readArray a 1 .== 3
  , testCase "uninterpreted function" $ assert $ isSatisfiableWith cvc5 $ \(x :: SFloat) ->
      (uninterpret "f" x :: SFloat) .== 1 .&& x .== 2
  , testCase "table" $ assert $ isSatisfiableWith cvc5 table
  , testCase "bit-vector introduced in query" $ do
      result <- runSMT $ do
        x <- sFloat "x"
        constrain $ x .> 1
        query $ do
          constrain $ fromSFloat sRoundNearestTiesToEven x .== (3 :: SWord8)
          checkSat
      result == Sat @? show result
  , testCase "cvc5 floating-point model" $ do
      m <- satWith cvc5 $ do x <- sFloat "x"
                             pure @Symbolic $ x + 1 .== 2
      case getModelValue "x" m of
        Just x  -> (x :: Float) + 1 == 2 @? show m
        Nothing -> assertFailure $ show m
  , goldenString "queryFloatingPointLogic" $ withSystemTempDirectory "sbv-logic" $ \dir -> do
      let logFile = dir </> "query.smt2"
          logic   = unlines . filter ("(set-logic " `isPrefixOf`) . lines
      runSMTWith z3{transcript = Just logFile} $ do
        setLogic QF_FPBV
        x <- sFloat "x"
        constrain $ x .== 1
        query ensureSat
      concatMap logic <$> sequence
        [ generateSMTBenchmarkSat $ \(x :: SFloat) -> x .== 1
        , generateSMTBenchmarkSat $ \(x :: SFloat) (i :: SWord8) -> x .== 1 .&& i .== 0
        , generateSMTBenchmarkSat table
        , readFile logFile
        ]
  ]
  where table (x :: SFloat) (i :: SWord8) = x .== 1 .&& select [10, 20, 30 :: SWord8] 0 i .== 20

recursiveLogic :: TestTree
recursiveLogic = testGroup "recursiveLogic"
  [ forSolver "z3" z3
  , forSolver "cvc5" cvc5
  , goldenString "queryRecursiveLogic" $ do
      let logic = unlines . filter ("(set-logic " `isPrefixOf`) . lines
      concatMap logic <$> sequence
        [ generateSMTBenchmarkSat $ \i -> twice i .== 2
        , generateSMTBenchmarkSat $ \i -> cnt i .== 2
        , generateSMTBenchmarkSat $ \i -> f i .== 2
        , generateSMTBenchmarkSat mixed
        ]
  ]
  where forSolver nm cfg = testGroup nm
          [ testCase "bit-vector" $ assert $ isSatisfiableWith cfg $ \i -> cnt i .== 2
          , testCase "with float" $ assert $ isSatisfiableWith cfg mixed
          ]

        mixed (x :: SFloat) i = x .== 1 .&& cnt i .== 2

        twice, cnt, f, g :: SWord8 -> SWord8
        twice = smtFunction "twice" $ \v -> v + v
        cnt   = smtFunction "cnt"   $ \v -> ite (v .== 0) 0 (1 + cnt (v - 1))
        f     = smtFunction "f"     $ \v -> ite (v .== 0) 0 (1 + g (v - 1))
        g     = smtFunction "g"     $ \v -> ite (v .== 0) 0 (1 + f (v - 1))

-- Initializing a table requires an assertion. A hidden check-sat here used
-- to switch (x, y) from (10, 0) to (0, 10) in the middle of reading a model.
queryModelReads :: TestTree
queryModelReads = testGroup "queryModelReads"
  [ goldenString "queryModelReads_table" $ do
      result <- C.try $ runSMT $ do
        x <- sInteger "x"
        y <- sInteger "y"
        constrain $ x + y .== 10
        query $ do
          ensureSat
          before <- (,) <$> getValue x <*> getValue y
          _ <- getValue (table (x * y - 7))
          after <- (,) <$> getValue x <*> getValue y
          pure (before, after)
      pure $ case result of
               Left (C.ErrorCall msg) -> msg
               Right values           -> show values
  , goldenString "queryModelReads_sort" $ do
      result <- C.try $ runSMT $ do
        x <- sInteger "x"
        query $ ensureSat >> getValue (M.sJust x)
      pure $ case result of
               Left (C.ErrorCall msg) -> msg
               Right v                -> show v
  , goldenString "queryModelReads_local" $ withSystemTempDirectory "sbv-model" $ \dir -> do
      let logFile = dir </> "solver.smt2"
      runSMTWith z3{transcript = Just logFile} $ do
        x <- sInteger "x"
        y <- sInteger "y"
        let cached = x + 1
            shared = cached + 7
            term   = shared * shared + shared
        constrain $ cached .== 3
        query $ do
          ensureSat
          _ <- getValue y  -- Declared, but never used in an expression.
          values <- mapM getValue [x, cached, term, term, x]
          io $ values == [2, 3, 110, 110, 2] @? show values
          -- Reuse the temporary node numbers for something else first.
          constrain $ x + 13 .== 15
          constrain $ term .== 110
          ensureSat
          v <- getValue term
          io $ v == 110 @? show v
      let keep l | "[getValue]" `isInfixOf` l = [unwords (drop 2 (words l))]
                 | "(" `isPrefixOf` l         = [l]
                 | True                       = []
      unlines . dropWhile (/= "(check-sat)") . concatMap keep . lines <$> readFile logFile
  , testGroup "local reads" $ map localReads [("z3", z3), ("cvc5", cvc5)]
  , testCase "before the first check" $ expectSBVError ["Data.SBV.getValue", "checkSat"] $ runSMT $ do
      x <- sInteger "x"
      query $ do
        constrain $ x .== 7
        getValue x
  , testCase "new assertion" $ expectSBVError ["Data.SBV.getValue", "checkSat"] $ runSMT $ do
      x <- sInteger "x"
      query $ do
        ensureSat
        constrain $ x .== 7
        getValue x
  , goldenString "queryModelReads_pending" $ do
      result <- C.try $ runSMT $ do
        x <- sInteger "x"
        query $ do
          ensureSat
          constrain $ x .== 7
          getModel
      pure $ case result of
               Left (C.ErrorCall msg) -> msg
               Right model            -> show model
  , testCase "late array read needs only definitions" $ do
      result <- runSMT $ do
        a <- sArray "a" :: Symbolic (SArray Integer Integer)
        query $ do
          ensureSat
          getValue (readArray (writeArray a 1 2) 1)
      result == 2 @? show result
  , testGroup "assertion stack" $ map stackTests [("z3", z3), ("cvc5", cvc5)]
  , testGroup "model readers" $ map readerTests [("z3", z3), ("cvc5", cvc5)]
  , testGroup "model after Unsat" $ map unsatModel [("z3", z3), ("cvc5", cvc5)]
  -- Simulate Unknown while controlling whether Z3 has a candidate model.
  , testCase "candidate after Unknown" $ runSMTWith z3{smtLib2Compliant = False} $ do
      x <- sInteger "x"
      constrain $ x .== 42
      query $ do
        ensureSat
        cs <- checkSatUsing "(echo \"unknown\")"
        v  <- getValue x
        io $ (cs, v) == (Unk, 42) @? show (cs, v)
  , testGroup "no model after Unknown"
      [ testCase "ordinary" $ missingModel id
      , testCase "timed"    $ missingModel (timeout 2000000)
      ]
  , testCase "model after optimization" $ runSMT $ do
      x <- sWord8 "x"
      maximize "best" x
      query $ do
        _ <- getOptimizeResult Lexicographic
        expectQueryError "Call checkSat after getOptimizeResult" getModel
        ensureSat
        m <- getModel
        io $ (fromCV @Word8 <$> lookup "x" (modelAssocs m)) == Just 255 @? show m
  , testGroup "assumptions" $ map assuming [("z3", z3), ("cvc5", cvc5)]
  ]
  where table :: SInteger -> SInteger
        table = select [10, 20, 30] 0

        missingModel wrap = do
          result <- C.try $ runSMT $ do
            setOption $ OptionKeyword ":rlimit" ["1"]
            x <- sInteger "x"
            constrain $ x * x .> 10
            query $ do
              cs <- checkSat
              io $ cs == Unk @? show cs
              wrap (getValue x)
          case result of
            Left e  -> "No model is available after Unknown" `isInfixOf` sbvExceptionDescription e @? show e
            Right v -> assertFailure $ "Unexpected model value: " ++ show v

        unsatModel (nm, cfg) = testCase nm $ runSMTWith cfg $ do
          setOption $ ProduceAssignments True
          x <- sInteger "x"
          let f = uninterpret "readerFunction" :: SInteger -> SInteger
          namedConstraint "positive" $ observe "ox" x .> 0
          constrain $ f x .== 1
          query $ do
            cs <- checkSatAssuming [x .< 0]
            io $ cs == Unsat @? show cs
            let noModel reader = expectQueryError ("Data.SBV." ++ reader ++ ": No model is available after Unsat")
            noModel "getValue"       (getValue x)
            noModel "getModel"       getModel
            noModel "getFunction"    (getFunction f)
            noModel "getObservables" getObservables
            noModel "getAssignment"  getAssignment
            ensureSat
            v <- getValue x
            io $ v > 0 @? show v

        stackTests (nm, cfg) = testGroup nm
          [ stackTest "resetAssertions" (pure ()) resetAssertions 42
          , stackTest "pop"             (push 1)  (pop 1)         42
          , stackTest "push"            (pure ()) (push 1)        101
          ]
          where stackTest :: String -> Query () -> Query () -> Integer -> TestTree
                stackTest testName setup change expected = testCase testName $ do
                  result <- runSMTWith cfg $ do
                    x <- sInteger "x"
                    query $ do
                      setup
                      constrain $ x .== 101
                      ensureSat
                      before <- getValue x
                      change
                      expectQueryError "checkSatAssuming" $ getValue x
                      cs <- checkSatAssuming [x .== literal expected]
                      io $ cs == Sat @? show cs
                      after <- getValue x
                      pure (before, after)
                  result == (101, expected) @? show result

        -- A reset can leave a stale interpretation in the solver. Check
        -- each reader separately, then reuse the same session with x = 42.
        readerTests (nm, cfg) = testGroup nm
          [ testCase readerName $ runSMTWith cfg $ do
              setOption $ ProduceAssignments True
              x <- sInteger "x"
              query $ do
                namedConstraint "old" $ observe "ox" x .== 101
                constrain $ f 0 .== 77
                ensureSat
                resetAssertions
                let blocked = expectQueryError ("Data.SBV." ++ readerName ++ ": Check satisfiability") readIt
                    recheck = do ensureSat
                                 ok <- readIt
                                 io $ ok @? "Expected the new model"
                blocked
                namedConstraint "fresh" $ x .== 42
                constrain $ f 0 .== x
                recheck
                push 1
                blocked
                recheck
                pop 1
                blocked
                recheck
                inNewAssertionStack recheck
                blocked
                recheck
          | (readerName, readIt) <-
              [ ("getModel",       do m <- getModel
                                      pure $ (fromCV @Integer <$> lookup "x" (modelAssocs m)) == Just 42)
              , ("getFunction",    do r <- getFunction f
                                      pure $ case r of
                                               Right (rows, def) -> fromMaybe def (lookup 0 rows) == 42
                                               Left{}            -> False)
              , ("getObservables", (== [42]) . map (fromCV @Integer . snd) <$> getObservables)
              , ("getAssignment",  elem ("fresh", True) <$> getAssignment)
              ]
          ]
          where f = uninterpret "readerFunction" :: SInteger -> SInteger

        localReads (nm, cfg) = testGroup nm
          [ testCase "first-use sorts" $ runSMTWith cfg $ do
              x <- sInteger "x"
              constrain $ x .== 2
              query $ do
                ensureSat
                let pair = Tuple.tuple (x, x)
                    just = M.sJust x
                expectQueryError "registerType" (getValue pair)
                expectQueryError "registerType" (getValue just)
                expectQueryError "registerType" (getValue (1/2 :: SRational))
                v <- getValue x
                io $ v == 2 @? show v
                registerType (Proxy @(Integer, Integer))
                registerType (Proxy @(Maybe Integer))
                ensureSat
                r <- (,) <$> getValue pair <*> getValue just
                io $ r == ((2, 2), Just 2) @? show r
          , testCase "late real, float and string" $ runSMTWith cfg $ do
              r <- sReal "r"
              f <- sFloat "f"
              t <- sString "t"
              constrain $ r .== 1/3 .&& f .== 1.5 .&& t .== literal "abc"
              query $ do
                ensureSat
                a <- getValue (r + 1/3)
                b <- getValue (f * 2)
                c <- getValue (t .== literal "xyz")
                io $ (a, b, c) == (2/3, 3, False) @? show (a, b, c)
          , testCase "definition invalidates the model" $ runSMTWith cfg $ do
              x <- sInteger "x"
              query $ do
                ensureSat
                _ <- sendRequestToSolver "(define-fun late () Int 1)"
                expectQueryError "declaration or definition" (getValue x)
                ensureSat
                _ <- getValue x
                pure ()
          , testCase "unsent cache entry" $ runSMTWith cfg $ do
              x <- sInteger "x"
              let t = x + 3
              query $ do
                ensureSat
                -- Deliberately bypass incremental submission to test the invariant.
                _ <- QueryT $ ReaderT (`sbvToSV` t)
                expectQueryError "not been sent" (getValue t)
          , testCase "declaration invalidates all readers" $ runSMTWith cfg $ do
              x <- sInteger "x"
              let f = uninterpret "localFunction" :: SInteger -> SInteger
              constrain $ f x .== 7
              query $ do
                ensureSat
                _ <- freshVar @Integer "v"
                let stale :: Query a -> Query ()
                    stale = expectQueryError "declaration or definition"
                stale (getValue x)
                stale getModel
                stale (getFunction f)
                stale getAssignment
                stale getObservables
                ensureSat
                v <- getValue (f x)
                io $ v == 7 @? show v
          , testCase "nested stack and new bit width" $ runSMTWith cfg $ do
              x <- sWord8 "x"
              query $ inNewAssertionStack $ inNewAssertionStack $ do
                constrain $ x .== 12
                ensureSat
                let t = sFromIntegral x + 1 :: SWord16
                v <- getValue t
                io $ v == 13 @? show v
                cs <- checkSatAssuming [t .== 13]
                w <- getValue t
                io $ (cs, w) == (Sat, 13) @? show (cs, w)
          , testCase "rejected function and observable" $ runSMTWith cfg $ do
              x <- sInteger "x"
              let f = uninterpret "lateFunction" :: SInteger -> SInteger
              query $ do
                ensureSat
                expectQueryError "lateFunction" (getValue (f x))
                expectQueryError "observable" (getValue (observe "late" x))
                let a = lambdaArray (+1) :: SArray Integer Integer
                expectQueryError "array lambda" (getValue (readArray a x))
                os <- getObservables
                io $ null os @? show os
                constrain $ f x .== 12
                ensureSat
                v <- getValue (f x)
                io $ v == 12 @? show v
          ]

        assuming (nm, cfg) = testGroup nm
          [ testCase "rejected table leaves the model intact" $ withSystemTempDirectory "sbv-model" $ \dir -> do
              let logFile = dir </> "solver.smt2"
              result <- runSMTWith cfg{transcript = Just logFile} $ do
                x <- sInteger "x"
                query $ do
                  let check = do cs <- checkSatAssuming [x .== 1]
                                 io $ cs == Sat @? show cs
                  check
                  expectQueryError "lookup table" $ getValue (table x)
                  v <- getValue x
                  io $ v == 1 @? show v
                  constrain $ table x .== 20
                  check
                  (,) <$> getValue x <*> getValue (table x)
              result == (1, 20) @? show result
              commands <- lines <$> readFile logFile
              let checks = filter (isPrefixOf "(check-sat") commands
              length checks == 2 && all (isPrefixOf "(check-sat-assuming") checks @? show checks
          , testCase "pre-registered table" $ do
              result <- runSMTWith cfg $ do
                x <- sInteger "x"
                constrain $ table x .>= 0
                query $ do
                  cs <- checkSatAssuming [x .== 2]
                  io $ cs == Sat @? show cs
                  mapM getValue [x, table x, x + 1, table (x - 1), x]
              result == [2, 30, 3, 20, 2] @? show result
          ]

-- After resetAssertions Z3 can still return the old core and proof, and
-- asking cvc5 for either can terminate the solver process.
queryUnsatReads :: TestTree
queryUnsatReads = testGroup "queryUnsatReads"
  [ goldenString "queryUnsatReads_reset" $ do
      result <- C.try $ runSMT $ do
        setOption $ ProduceUnsatCores True
        x <- sInteger "x"
        query $ do
          namedConstraint "a" $ x .> 100
          namedConstraint "b" $ x .< 0
          unsatCheck
          resetAssertions
          getUnsatCore
      pure $ case result of
               Left (C.ErrorCall msg) -> msg
               Right core             -> show core
  , readers "z3" z3
  , readers "cvc5" cvc5
  , testCase "MathSAT interpolant" $ runSMTWith mathSAT $ do
      setOption $ ProduceInterpolants True
      x <- sInteger "x"
      constrainWithAttribute [(":interpolation-group", "a")] $ x .> 100
      constrainWithAttribute [(":interpolation-group", "b")] $ x .< 0
      query $ do
        unsatCheck
        i <- getInterpolantMathSAT ["a"]
        io $ not (null i) @? "Expected an interpolant"
        resetAssertions
        expectQueryError "Data.SBV.getInterpolantMathSAT" $ getInterpolantMathSAT ["a"]
  ]
  where unsatCheck = do cs <- checkSat
                        io $ cs == Unsat @? show cs

        readers nm cfg = testGroup nm
          [ testCase "core after reset" $ runSMTWith cfg $ do
              setOption $ ProduceUnsatCores True
              x <- sInteger "x"
              query $ do
                namedConstraint "a" $ x .> 100
                namedConstraint "b" $ x .< 0
                unsatCheck
                resetAssertions
                expectQueryError "Data.SBV.getUnsatCore" getUnsatCore
                namedConstraint "c" $ x .== 1
                namedConstraint "d" $ x .== 2
                unsatCheck
                core <- getUnsatCore
                io $ sort core == ["c", "d"] @? show core
          , testCase "proof after reset" $ runSMTWith cfg $ do
              setOption $ ProduceProofs True
              x <- sInteger "x"
              query $ do
                constrain $ x .> 100
                constrain $ x .< 0
                unsatCheck
                resetAssertions
                expectQueryError "Data.SBV.getProof" getProof
                constrain $ x .== 1
                constrain $ x .== 2
                unsatCheck
                proof <- getProof
                io $ not (null proof) @? "Expected a proof"
          , testCase "core requires current Unsat" $ runSMTWith cfg $ do
              setOption $ ProduceUnsatCores True
              x <- sBool "x"
              namedConstraint "positive" x
              query $ do
                let blocked = expectQueryError "Data.SBV.getUnsatCore" getUnsatCore
                blocked
                cs <- checkSatAssuming [sNot x]
                io $ cs == Unsat @? show cs
                core <- getUnsatCore
                io $ "positive" `elem` core @? show core
                ensureSat
                blocked
                push 1
                namedConstraint "negative" $ sNot x
                unsatCheck
                constrain x
                blocked
                unsatCheck
                pop 1
                blocked
          ]

-- A raw check counts once its answer has been read. An echo can return
-- the same text as a check, but must never authorize a model or core read.
queryRawChecks :: TestTree
queryRawChecks = testGroup "queryRawChecks" $ map testsFor [("z3", z3), ("cvc5", cvc5)]
  where testsFor (nm, cfg) = testGroup nm
          [ testCase "request" $ runSMTWith cfg $ do
              setOption $ ProduceUnsatCores True
              x <- sInteger "x"
              namedConstraint "one" $ x .== 1
              query $ do
                r <- sendRequestToSolver "  (check-sat)"
                io $ r == "sat" @? r
                v <- getValue x
                io $ v == 1 @? show v
                namedConstraint "two" $ x .== 2
                u <- sendRequestToSolver "(check-sat-assuming ())"
                io $ u == "unsat" @? u
                core <- getUnsatCore
                io $ sort core == ["one", "two"] @? show core
                resetAssertions
                expectQueryError "Data.SBV.getUnsatCore" getUnsatCore
          , testCase "separate send and receive" $ runSMTWith cfg $ do
              setOption $ ProduceUnsatCores True
              x <- sInteger "x"
              namedConstraint "one" $ x .== 1
              query $ do
                let check expected = do sendStringToSolver "(check-sat)"
                                        expectQueryError "Data.SBV.getValue" $ getValue x
                                        rs <- retrieveResponseFromSolver "check" Nothing
                                        io $ rs == [expected] @? show rs
                check "sat"
                v <- getValue x
                io $ v == 1 @? show v
                namedConstraint "two" $ x .== 2
                check "unsat"
                core <- getUnsatCore
                io $ sort core == ["one", "two"] @? show core
          , testCase "echo" $ runSMTWith cfg $ do
              x <- sInteger "x"
              query $ do
                _ <- sendRequestToSolver "(echo \"sat\")"
                expectQueryError "Data.SBV.getValue" $ getValue x
                sendStringToSolver "(echo \"unsat\")"
                _ <- retrieveResponseFromSolver "echo" Nothing
                expectQueryError "Data.SBV.getUnsatCore" getUnsatCore
          , testCase "ambiguous replies" $ runSMTWith cfg $ do
              x <- sInteger "x"
              query $ do
                sendStringToSolver "(check-sat)"
                sendStringToSolver "(echo \"unsat\")"
                rs <- retrieveResponseFromSolver "batch" Nothing
                io $ length rs == 2 @? show rs
                expectQueryError "Data.SBV.getValue" $ getValue x
                expectQueryError "Data.SBV.getUnsatCore" getUnsatCore
          ]

queryContexts :: TestTree
queryContexts = testGroup "query contexts"
  [ testCase "failed context leaves no partial declarations" $ runSMT $ do
      x <- sInteger "x"
      let positive = x .> 0
      query $ do
        expectQueryError "failed term" $ namedConstraint "retry" (ite positive (x .< 3) (error "failed term"))
        namedConstraint "retry" positive
        ensureSat
  , testCase "retry a failed query measure check" $ runSMT $ do
      x <- sInteger "x"
      let f :: SInteger -> SInteger
          f = smtFunction "loop" $ \n -> 1 + f n
          attempt = expectQueryError "Cannot determine a termination measure" $ constrain (f x .== 0)
      query $ do
        attempt
        attempt
        ensureSat
  , testCase "definition equalities survive pop and reset" $ do
      let backend = solver z3
          caps    = (capabilities backend){supportsDefineFun = False}
          cfg     = z3{solver = backend{capabilities = caps}}
      runSMTWith cfg $ do
        x <- sInteger "x"
        let y = x + 1
        query $ do
          inNewAssertionStack $ constrain (y .== 2)
          let check = do constrain (x .== 0 .&& y ./= 1)
                         cs <- checkSat
                         io $ cs == Unsat @? show cs
          check
          resetAssertions
          check
  , goldenString "queryNestedDeclarations" $ runSMT $ do
      setOption $ ProduceAssertions True
      query $ do
        (depth, t) <- inNewAssertionStack $ inNewAssertionStack $ do
          d <- getAssertionStackDepth
          _ <- freshVar "r" :: Query SRational
          i <- freshVar "i" :: Query SWord8
          let v = select [3, 7] 0 i :: SInteger
          constrain (v .== 3)
          pure (d, v)
        d <- getAssertionStackDepth
        restored <- getAssertions
        constrain (t .== 9)
        cs <- checkSat
        pure $ unlines $ ["Depths " ++ show (depth, d)] ++ sort restored ++ [show cs]
  ]

queryNames :: TestTree
queryNames = testGroup "query result names"
  [ testCase "constraint collides with a constant" $ expectSBVError ["s3", "internal node"] $ runSMT $ do
      x <- sInteger "x"
      constrain (x .> 0)
      namedConstraint "s3" (x .< 4)
      query checkSat
  , testCase "constraint collides with an existing input" $ expectSBVError ["s0", "internal node"] $ runSMT $ do
      x <- sInteger "x"
      query $ namedConstraint "s0" (x .> 0)
  , testCase "input created after constraint" $ expectSBVError ["s1", "internal node"] $ runSMT $ do
      b <- sBool "b"
      namedConstraint "s1" b
      query (freshVar "later" :: Query SInteger)
  , testCase "node number with leading zero is a distinct name" $ runSMT $ do
      b <- sBool "b"
      namedConstraint "s00" b
      query ensureSat
  , goldenString "queryNames_assignment" $ do
      result <- runSMT $ do
        setOption $ ProduceAssignments True
        x <- sInteger "x"
        namedConstraint "positive" (x .> 0)
        query $ do
          namedConstraint "s999" (x .< 4)
          ensureSat
          getAssignment
      pure $ show (sort result) ++ "\n"
  , goldenString "queryNames_core" $ do
      result <- runSMT $ do
        setOption $ ProduceUnsatCores True
        x <- sInteger "x"
        namedConstraint "__assumption_proxy_s99_101" (x .> 0)
        query $ do
          _ <- checkSatAssuming [x .< 0]
          getUnsatCore
      pure $ show result ++ "\n"
  , goldenString "queryNames_abduct" $ runSMTWith cvc5 $ do
      setOption $ ProduceAbducts True
      x <- sInteger "first input"
      y <- sInteger "y"
      constrain $ x .>= 0
      query $ do
        first  <- getAbduct Nothing "abd" (x + y .>= 2)
        second <- getAbductNext
        pure $ unlines [first, second]
  , testCase "rename only free symbols in an abduct" $ do
      let body = "(define-fun abd () Bool (let ((s0 s0)) (= s0 \"s0\")))"
          change cmd | T.pack "(get-abduct " `T.isPrefixOf` cmd
                     = T.pack $ "(echo \"" ++ concatMap escape body ++ "\")"
                     | True = cmd
          escape '"' = "\"\""
          escape c   = [c]
      result <- runSMTWith z3{smtLib2Compliant = False, solver = (solver z3){preprocess = change}} $ do
        x <- sString "x"
        query $ getAbduct Nothing "abd" (x .== literal "s0")
      result == "(define-fun abd () Bool (let ((s0 x)) (= s0 \"s0\")))" @? result
  ]

-- cvc5 can continue enumerating abducts for the old assertions after a reset.
queryAbducts :: TestTree
queryAbducts = testGroup "queryAbducts"
  [ goldenString "queryAbducts_reset" $ do
      r <- C.try $ withAbducts $ \goal -> do
        start goal
        resetAssertions
        getAbductNext
      pure $ case r of
               Left (C.ErrorCall msg) -> msg
               Right reply            -> reply
  , testCase "restart after reset" $ withAbducts $ \goal -> do
      start goal
      resetAssertions
      blocked
      start goal
      next
      next
  , testCase "no search" $ withAbducts $ const blocked
  , testCase "new assertion" $ withAbducts $ \goal -> start goal >> constrain sFalse >> blocked
  , testCase "push" $ withAbducts $ \goal -> start goal >> push 1 >> blocked
  , testCase "pop" $ withAbducts $ \goal -> push 1 >> start goal >> pop 1 >> blocked
  , testCase "checkSat" $ withAbducts $ \goal -> start goal >> ensureSat >> blocked
  , testCase "abduction replaces the model" $ withAbducts $ \goal -> do
      ensureSat
      start goal
      expectQueryError "Data.SBV.getModel" getModel
      next
  , testCase "declaration" $ withAbducts $ \goal -> start goal >> freshVar_ @Integer >> blocked
  , testCase "failed replacement" $ withAbducts $ \goal -> do
      start goal
      getAbduct onlyTrue "empty" sFalse >>= failed
      blocked
  , testCase "exhausted" $ withAbducts $ \_ -> do
      getAbduct onlyTrue "abd" sTrue >>= found
      getAbductNext >>= failed
      blocked
  , testCase "raw request" $ withAbducts $ \_ -> do
      sendRequestToSolver rawAbduct >>= found
      getAbductNext >>= failed
  , testCase "separate send and receive" $ withAbducts $ \_ -> do
      sendStringToSolver rawAbduct
      replies <- retrieveResponseFromSolver "abduct" Nothing
      io $ length replies == 1 @? show replies
      getAbductNext >>= failed
  ]
  where withAbducts action = runSMTWith cvc5 $ do
          setOption $ ProduceAbducts True
          x <- sInteger "x"
          y <- sInteger "y"
          constrain $ x .>= 0
          query $ timeout 5000000 $ action (x + y .== 2)

        onlyTrue   = Just " ((B Bool)) ((B Bool (true)))"
        rawAbduct  = "(get-abduct abd true ((B Bool)) ((B Bool (true))))"
        blocked    = expectQueryError "Data.SBV.getAbductNext" getAbductNext
        start goal = getAbduct Nothing "abd" goal >>= found
        next       = getAbductNext >>= found
        found r    = io $ "(define-fun abd " `isPrefixOf` r @? r
        failed r   = io $ r == "fail" @? r

-- Z3 can share parts of a large table with nested let bindings. Check
-- the actual interpretation, including any key covered by the default.
tableTests :: TestTree
tableTests = testGroup "function tables"
  [ testCase "character keys and results" $ do
      let f = uninterpret "charFun" :: SChar -> SChar
          keys = ['\0', '"', '\\', '\xff', '\x100', '\xd800', '\xffff', '\x10000', '\x2ffff']
          points = zip keys (reverse keys)
      (result, model) <- runSMT $ do
        forM_ points $ \(x, y) -> constrain $ f (literal x) .== literal y
        query $ ensureSat >> ((,) <$> getFunction f <*> getModel)
      case result of
        Right (rows, def) -> forM_ points $ \(x, y) -> fromMaybe def (lookup x rows) == y @? show result
        Left{}            -> assertFailure $ show result
      case modelUIFuns model of
        [("charFun", (_, _, Right (rows, def)))] -> do
          let table = [(map (fromCV @Char) xs, fromCV @Char v) | (xs, v) <- rows]
          forM_ points $ \(x, y) -> fromMaybe (fromCV @Char def) (lookup [x] table) == y @? show table
        other -> assertFailure $ show other
  , testCase "two arguments" $ do
      let f = uninterpret "binaryTable" :: SInteger -> SInteger -> SInteger
          points = [((i, -i), i * i) | i <- [1..32]]
      result <- runSMT $ do
        forM_ points $ \((x, y), z) -> constrain $ f (literal x) (literal y) .== literal z
        query $ ensureSat >> getFunction f
      case result of
        Right (rows, def) -> forM_ points $ \(k, v) -> fromMaybe def (lookup k rows) == v @? show result
        Left{}            -> assertFailure $ show result
  , testCase "parallel bindings, shadowing and repeated keys" $ do
      let expr = "(let ((x 1) (a ((as const (Array Int Int)) 0)))\
                 \  (let ((x 2) (|saved| x) (a (store a x 3)))\
                 \    (store (store a x 4) saved 5)))"
      case parseSExpr expr of
        Left err -> assertFailure err
        Right e -> case parseSExprFunction e of
          Just (Right ([([ENum (1, _, _)], ENum (5, _, _)), ([ENum (2, _, _)], ENum (4, _, _))], ENum (0, _, _))) -> pure ()
          other -> assertFailure $ show other
  , testCase "quoted symbol and string literal" $ do
      let expr = "(let ((|\"x\"| \"y\")) (store ((as const (Array String String)) |\"x\"|) \"x\" \"z\"))"
      case parseSExpr expr of
        Left err -> assertFailure err
        Right e -> case parseSExprFunction e of
          Just (Right ([([ECon "\"x\""], ECon "\"z\"")], ECon "\"y\"")) -> pure ()
          other -> assertFailure $ show other
  , testCase "unsupported let-wrapped lambda stays raw" $
      case parseSExpr "(let ((x 1)) (lambda ((x Int)) (+ x 1)))" of
        Right e | Nothing <- parseSExprFunction e -> pure ()
        other -> assertFailure $ show other
  ]

-- | Discovery must support sorts without concrete defaults and preserve the
-- model produced by checkSatAssuming, including when discovery fails.
discoveryTests :: (String, SMTConfig) -> TestTree
discoveryTests (solverName, cfg) = testGroup solverName
  [ testCase "quoted function expression formatting" $ do
      let f = uninterpret "|quotedPretty|" :: SInteger -> SInteger
      result <- runSMTWith cfg $ do
        setupFunctionModels solverName
        constrain $ \(Forall x) -> f x .== 3 * x
        query $ ensureSat >> getFunction f
      case result of
        Left (rendered, _) -> do
          "quotedPretty " `isPrefixOf` rendered @? "Expected the function name in the formatted interpretation"
          not ("fromSMTLib" `isInfixOf` rendered) @? "Expected the lambda to be formatted despite optional name quoting"
        Right{} -> assertFailure "Expected an expression for the nonconstant integer function"
  , testGroup "registered calling convention"
      [ testCase (if registeredCurried then "curried" else "uncurried") $ do
          let curried   = uninterpret "registeredShape" :: SInteger -> SInteger -> SInteger
              uncurried = uninterpret "registeredShape" :: (SInteger, SInteger) -> SInteger
              f x y | registeredCurried = curried x y
                    | True             = uncurried (x, y)
          result <- runSMTWith cfg $ do
            setupFunctionModels solverName
            constrain $ \(Forall x) (Forall y) -> f x y .== 3 * x + y
            query $ do
              ensureSat
              if registeredCurried then getFunction uncurried else getFunction curried
          case result of
            Left (_, (isCurried, _, _)) -> isCurried == registeredCurried @? "Reading through an alias must preserve the registered display convention"
            Right{} -> assertFailure "Expected an expression for the nonconstant integer function"
      | registeredCurried <- [True, False]
      ]
  , testCase "uninterpreted argument sort" $ do
      let f = uninterpret "discovery.sort" :: SBV RegistrationSort -> SInteger
      result <- runSMTWith cfg $ do
        registerFunction f
        query $ ensureSat >> getFunction f
      case result of
        Right{} -> pure ()
        Left{}  -> assertFailure "Expected an interpretation of the unused function"
  , testCase "uncurried function with an uninterpreted argument sort" $ do
      let f = uninterpret "discovery.uncurried" :: (SBV RegistrationSort, SBool) -> SInteger
      result <- runSMTWith cfg $ do
        registerFunction f
        query $ ensureSat >> getFunction f
      case result of
        Right{} -> pure ()
        Left{}  -> assertFailure "Expected an interpretation of the unused uncurried function"
  , testCase "function first used in a query" $ do
      let f = uninterpret "discovery.used" :: SInteger -> SInteger
      result <- runSMTWith cfg $ query $ do
        constrain $ f 5 .== 17
        ensureSat
        getFunction f
      case result of
        Right (table, def) -> fromMaybe def (lookup 5 table) == 17 @? "The interpretation must satisfy the constraint"
        Left{}            -> assertFailure "Expected a value association for the constrained function"
  , testGroup "quoted names"
      [ testCase nm $ withSystemTempDirectory "sbv-quoted-function" $ \dir -> do
          let logFile = dir </> "solver.smt2"
              f = uninterpret nm :: SInteger -> SInteger
          result <- runSMTWith cfg{transcript = Just logFile} $ do
            constrain $ f 5 .== 17
            query $ ensureSat >> getFunction f
          case result of
            Right (table, def) -> fromMaybe def (lookup 5 table) == 17 @? "The quoted function must satisfy its constraint"
            Left{}            -> assertFailure "Expected a value association for the quoted function"
          logText <- readFile logFile
          ("(get-value (" ++ nm ++ "))") `isInfixOf` logText @? "Expected an explicitly quoted function lookup"
      | nm <- ["|quotedFunction|", "|function with spaces|"]
      ]
  , testGroup "quoted names in models"
      [ testCase (nm ++ if constrained then " constrained" else " unused") $ do
          let f = uninterpret nm :: SInteger -> SInteger
          model <- runSMTWith cfg $ do
            if constrained then constrain $ f 5 .== 17 else registerFunction f
            query $ ensureSat >> getModel
          case modelUIFuns model of
            [(modelName, (_, _, Right (table, def)))] -> do
              modelName == filter (/= '|') nm @? "Expected the quoted function in the model"
              when constrained $ do
                let values = [(map (fromCV @Integer) args, fromCV @Integer value) | (args, value) <- table]
                fromMaybe (fromCV @Integer def) (lookup [5] values) == 17 @? "The model interpretation must satisfy the constraint"
            other -> assertFailure $ "Expected a function interpretation in the model, received: " ++ show other
      | nm <- ["|quotedFunction|", "|function with spaces|"], constrained <- [False, True]
      ]
  , testCase "discovery preserves the current model" $
      withSystemTempDirectory "sbv-discovery" $ \dir -> do
        let logFile = dir </> "solver.smt2"
            f = uninterpret "discovery.binary" :: SBool -> SBool -> SBool
        runSMTWith cfg{transcript = Just logFile} $ do
          x <- sBool "x"
          registerFunction f
          query $ do
            cs <- checkSatAssuming [x]
            io $ cs == Sat @? "Expected satisfiable assumptions"
            before <- getValue x
            _ <- getFunction f
            _ <- getFunction f
            after <- getValue x
            io $ before && after @? "Function discovery must preserve the assumed model"
        logText <- readFile logFile
        let commands = filter ("(" `isPrefixOf`) $ lines logText
            afterCheck = drop 1 $ dropWhile (not . ("(check-sat" `isPrefixOf`)) commands
        length (filter ("(check-sat-assuming" `isPrefixOf`) commands) == 1
          @? "Expected exactly one check with assumptions in the transcript"
        all (\cmd -> not $ any (`isPrefixOf` cmd) ["(declare-", "(define-", "(assert", "(check-sat"]) afterCheck
          @? "Model inspection must not emit declarations, assertions, or another satisfiability check"
  , testCase "failed discovery leaves the query usable" $ do
      let f = uninterpret "discovery.missing" :: SInteger -> SInteger
          wrongType = uninterpret "discovery.existing" :: SBool -> SBool
          existing  = uninterpret "discovery.existing" :: SInteger -> SInteger
      runSMTWith cfg $ do
        x <- sBool "x"
        registerFunction existing
        query $ do
          cs <- checkSatAssuming [x]
          io $ cs == Sat @? "Expected satisfiable assumptions"
          expectQueryError "is not registered in this context" $ getFunction f
          expectQueryError "used at incompatible SMT signatures" $ getFunction wrongType
          expectQueryError "Must be called on an uninterpreted function" $ getFunction ((+1) :: SInteger -> SInteger)
          value <- getValue x
          io $ value @? "Failed discovery must preserve the assumed model"
          -- A failed lookup must not poison the registry and prevent a later
          -- ordinary use from declaring the function to the solver.
          constrain $ f 0 .== 42
          ensureSat
          result <- getValue (f 0)
          io $ result == 42 @? "The function must remain usable after failed discovery"
  ]

-- | CVC5 needs first-order ALL (rather than SBV's default HO_ALL) and macro
-- expansion to produce models of these quantified function definitions.
setupFunctionModels :: String -> Symbolic ()
setupFunctionModels solverName = when (solverName == "cvc5") $ do
  setLogic $ CustomLogic "ALL"
  setOption $ OptionKeyword ":macros-quant" ["true"]
  setOption $ OptionKeyword ":macros-quant-mode" ["all"]

-- | Assert the positive raw fallback exactly, including whitespace and literal
-- spelling. Let-wrapped lambdas and as-array values bypass lambda formatting.
fallbackTests :: TestTree
fallbackTests = testGroup "raw function rendering"
  [ testGroup quotingCase
      [ testCase bodyName $ do
          let response = " \n ( ( " ++ actual ++ " ; before value )\n " ++ body ++ " ) ; after value\n ) \n"
          case parseSExpr response of
            Right (EApp [EApp [ECon _, value]]) -> do
              let rendered = formatFunctionResponse value response wanted True Nothing
              rendered == wanted ++ " = fromSMTLib " ++ body @? "Raw fallback changed the function value: " ++ show rendered
            other -> assertFailure $ "Expected a function response, received: " ++ show other
      | (bodyName, body) <-
          [ ("as-array", "(_ as-array helper)")
          , ("let-wrapped lambda", "(let ((offset 3))\n  (lambda ((x!1 Int)) (+ offset (* 2 x!1))))")
          , ("comments and spacing", "(let  ((offset 3)) ; keep this ) comment\n\t(lambda ((x!1 Int))  (+ offset x!1)))")
          , ("quoted literals", "(let ((|text )| \"he said \"\"hi\"\"; )))\")) (lambda ((x String)) |text )|))")
          , ("bit-vector spelling", "(let ((mask #x0f) (wide (_ bv7 16))) (lambda ((x (_ BitVec 8))) (bvand x mask)))")
          ]
      ]
  | (quotingCase, wanted, actual) <-
      [ ("unquoted",        "f",                  "f")
      , ("solver unquotes", "|f|",                "f")
      , ("solver quotes",   "f",                  "|f|")
      , ("quoted",          "|f|",                "|f|")
      , ("spaces in name",  "|name with spaces|", "|name with spaces|")
      ]
  ]

-- | Catch an error inside the same query so subsequent solver interactions
-- verify that discovery has not corrupted either side of the connection.
expectQueryError :: String -> Query a -> Query ()
expectQueryError expected (QueryT action) = QueryT $ ReaderT $ \st -> do
  result <- C.try $ runReaderT action st
  case result of
    Left (err :: C.ErrorCall) -> expected `isInfixOf` C.displayException err @? "Unexpected diagnostic: " ++ C.displayException err
    Right _                  -> assertFailure $ "Expected diagnostic containing: " ++ expected

-- | Exercise both rational equality helpers, repeated declarations, named and
-- unnamed fresh variables, and declarations surviving assertion-stack changes.
rationalTest :: String -> Bool -> Bool -> TestTree
rationalTest testName before inside = testCase testName $ do
  result <- runSMT $ do
    when before $ registerType (Proxy @Rational)
    query $ do
      when inside $ do registerType (Proxy @Rational)
                       registerType (Proxy @Rational)
      push 1
      x <- freshVar @Rational "x"
      constrain $ x .== 1/2
      ensureSat
      first <- getValue x
      pop 1
      y <- freshVar_ @Rational
      constrain $ y .== 1/3
      constrain $ y ./= 0
      ensureSat
      later <- getValue y
      pure (first, later)
  result == (1 % 2, 1 % 3) @? "Expected rational values across incremental contexts, received: " ++ show result
