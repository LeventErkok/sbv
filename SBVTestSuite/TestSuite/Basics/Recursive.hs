-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Recursive
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Some recursive definitions.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE OverloadedLists     #-}
{-# LANGUAGE QuasiQuotes         #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Recursive(tests) where

import Utils.SBVTestFramework

import Data.SBV.Internals  (genMkSymVar, unSBV, VarContext(..))

import Data.List (isInfixOf)
import qualified Data.Text as T

import qualified Data.SBV.List as L
import Data.SBV.Control (query, checkSatAssuming)
import qualified Data.SBV.Dynamic as D
import Data.SBV.TP (runTPWith, lemma, Proposition, calc, (|-), (=:), qed)
import Data.Typeable (Typeable)
import System.Timeout (timeout)

import qualified Control.Exception as C

import Documentation.SBV.Examples.Misc.Definitions (ack)
import Documentation.SBV.Examples.TP.McCarthy91    (mcCarthy91)

-- This is recursive and can't be symbolically simulated for arbitrary inputs.
-- But we can still prove a few things about it!
mgcd :: SWord8 -> SWord8 -> SWord8
mgcd a b = [sCase| b of
              _ | b .== 0 -> a
              _           -> mgcd b (a `sMod` b)
           |]

-- Same construction, expressed in terms of the dynamic interface
mgcdDyn :: Int -> IO ThmResult
mgcdDyn i = D.proveWith z3 $ do

              let var8 :: String -> Symbolic D.SVal
                  var8 nm = unSBV <$> genMkSymVar word8 (NonQueryVar (Just D.ALL)) (Just nm)

                  word8   = KBounded False 8
                  zero8   = D.svInteger word8 0

                  gcdDyn a b = D.svIte (b `D.svEqual` zero8) a (gcdDyn b (a `D.svRem` b))

              x <- var8 "x"

              let prop0 = gcdDyn zero8 x `D.svEqual` x
                  prop1 = gcdDyn x zero8 `D.svEqual` x

              return $  if i == 0 then prop0 else prop1

checkThm :: ThmResult -> Assertion
checkThm r = assert isThm
  where isThm = case r of
                  ThmResult Unsatisfiable{} -> return True :: IO Bool
                  ThmResult Satisfiable{}   -> return False
                  _                         -> error "checkThm: Unexpected result!"

-- | Test that auto-guess succeeds for an integer-recursive function (abs measure)
autoGuessInteger :: Assertion
autoGuessInteger = assertIsSat $ \(x :: SInteger) -> f x .== x
  where f :: SInteger -> SInteger
        f = smtFunction "autoGuessIntF" $ \x -> ite (x .<= 0) 0 (1 + f (x - 1))

-- | Test that auto-guess succeeds for a list-recursive function (length measure)
autoGuessList :: Assertion
autoGuessList = assertIsSat $ \(xs :: SList Integer) -> myLen xs .>= 0
  where myLen :: SList Integer -> SInteger
        myLen = smtFunction "autoGuessListLen" $ \xs ->
                  ite (L.null xs) 0 (1 + myLen (L.tail xs))

-- | Test that auto-guess fails when candidates exist but don't work (Ackermann)
autoGuessFailCandidates :: Assertion
autoGuessFailCandidates = do
  r <- C.try $ sat $ \(x :: SInteger) (y :: SInteger) -> ack' x y .== 0
  case r of
    Left (e :: C.SomeException) -> if "Cannot determine a termination measure" `isInfixOf` show e
                                      then pure ()
                                      else assertFailure $ "Unexpected exception: " ++ show e
    Right _                     -> assertFailure "Expected error for Ackermann auto-guess"
  where ack' :: SInteger -> SInteger -> SInteger
        ack' = smtFunction "ackermann" $ \m n ->
                ite (m .== 0) (n + 1)
                    (ite (n .== 0) (ack' (m - 1) 1)
                                   (ack' (m - 1) (ack' m (n - 1))))

-- | Test that auto-guess fails when no candidates can be derived (non-integer, non-list args)
autoGuessNoCandidates :: Assertion
autoGuessNoCandidates = do
  r <- C.try $ sat $ \(b :: SBool) -> h b .== 0
  case r of
    Left (e :: C.SomeException) -> if "No measure candidates" `isInfixOf` show e
                                      then pure ()
                                      else assertFailure $ "Unexpected exception: " ++ show e
    Right _                     -> assertFailure "Expected error for no-candidate auto-guess"
  where h :: SBool -> SInteger
        h = smtFunction "noCandidate" $ \b -> ite b (1 + h (sNot b)) 0

-- | Test that a non-recursive smtFunction without a measure is accepted
nonRecursiveNoMeasure :: Assertion
nonRecursiveNoMeasure = assertIsSat $ \(x :: SInteger) -> g x .== 4
  where g :: SInteger -> SInteger
        g = smtFunction "nonRecG" $ \x -> 2 * x

-- The order in which we discover the group must not decide which measures we check.
mutualMeasures :: TestTree
mutualMeasures = testGroup "mutual measures"
   [ testCase "bad measure, enter through explicit member" $ rejects bad
   , testCase "bad measure, enter through automatic member" $ rejects auto
   , testCase "bad measure, enter through valid member" $ rejects valid
   , testCase "bad measure, enter through invalid member" $ rejects invalid
   , testCase "negative measure" $
       expectSBVError ["Termination measure is not non-negative", "negativeStep", "Falsifiable"] $
         sat $ \n -> negative n .== n
   , testCase "distinct measures" $ assertIsThm $ \n -> n .== 3 .=> first n .== 6
   , testCase "distinct measures, reverse order" $ assertIsThm $ \n -> n .== 3 .=> second n .== 5
   , testCase "shared measure also covers self calls" $ do
       -- There is no automatic candidate for Bool. Both calls from g decrease.
       let f, g :: SBool -> SInteger
           f = smtFunctionWithMeasure "boolF" (\b -> ite b 1 0 :: SInteger, []) $ \b -> ite b (g (sNot b)) 0
           g = smtFunction "boolG" $ \b -> ite b (g (sNot b) + f (sNot b)) 0
       assertIsThm $ \b -> g b .== 0
   , testCase "cross calls decrease but a self call does not" $ do
       let f, g :: SInteger -> SInteger
           f = smtFunctionWithMeasure "badSelf" (abs, []) $ \n -> ite (n .<= 0) 0 (f n + g (n - 1))
           g = smtFunction "goodCross" (step f)
       expectSBVError ["Termination measure does not strictly decrease", "badSelf", "Falsifiable"] $
         runSMT $ do n <- sInteger "n"
                     constrain $ g n .== 0
                     query (pure ())
   , testCase "different argument lists" $ do
       let f :: SInteger -> SInteger
           f = smtFunctionWithMeasure "unary" (\n -> 2 * abs n + 1, []) $ \n -> ite (n .<= 0) 0 (g n 1)
           g :: SInteger -> SInteger -> SInteger
           g = smtFunctionWithMeasure "binary" (\n _ -> 2 * abs n, []) $ \n k -> ite (n .<= 0) 0 (k + f (n - 1))
       assertIsThm $ \n -> n .== 3 .=> f n .== 3
   , testCase "incompatible result types" $ do
       let f, g :: SInteger -> SInteger
           f = smtFunctionWithMeasure "intMeasure"  (abs, []) (step g)
           g = smtFunctionWithMeasure "wordMeasure" (\n -> sFromIntegral n :: SWord8, []) (step f)
       expectSBVError ["same result type"] $ sat $ \n -> f n .== n
   , testCase "no matching argument list" $ do
       let f :: SInteger -> SInteger
           f = smtFunctionWithMeasure "oneArg" (abs, []) $ \n -> ite (n .<= 0) 0 (g n 1)
           g :: SInteger -> SInteger -> SInteger
           g = smtFunction "twoArgs" $ \n k -> ite (n .<= 0) 0 (k + f (n - 1))
       expectSBVError ["No unique termination measure", "twoArgs"] $ sat $ \n -> f n .== n
   , testCase "ambiguous shared measure" $ do
       let f, g, h :: SInteger -> SInteger
           f = smtFunctionWithMeasure "stepF" (abs, []) (step g)
           g = smtFunctionWithMeasure "stepG" (\n -> abs n + 1, []) (step h)
           h = smtFunction "stepH" (step f)
       expectSBVError ["No unique termination measure", "stepH"] $ sat $ \n -> h n .== n
   , testCase "bad measure introduced in query" $
       expectSBVError ["Termination measure does not strictly decrease", "Falsifiable"] $ runSMT $ do
         n <- sInteger "n"
         query $ constrain $ auto n .== n
   ]
 where
   step f n  = ite (n .<= 0) 0 (1 + f (n - 1))
   rejects f = expectSBVError ["Termination measure does not strictly decrease", "Falsifiable", "before", "then"] $
                 sat $ \n -> f n .== n

   bad, auto, valid, invalid, negative, partner :: SInteger -> SInteger
   bad      = smtFunctionWithMeasure "badStep"      (const (1 :: SInteger),  []) (step auto)
   auto     = smtFunction            "autoStep"                                  (step bad)
   valid    = smtFunctionWithMeasure "validStep"    (abs,                    []) (step invalid)
   invalid  = smtFunctionWithMeasure "invalidStep"  (const (1 :: SInteger),  []) (step valid)
   negative = smtFunctionWithMeasure "negativeStep" (const (-1 :: SInteger), []) (step partner)
   partner  = smtFunction            "partnerStep"                               (step negative)

   -- first calls second at the same argument. Only the change of measure gives a decrease.
   first, second :: SInteger -> SInteger
   first  = smtFunctionWithMeasure "firstStep"  (\n -> 2 * abs n + 1, []) $ \n -> ite (n .<= 0) 0 (1 + second n)
   second = smtFunctionWithMeasure "secondStep" (\n -> 2 * abs n,     []) (step first)

-- Test admission at a symbolic argument constrained to 3. Unfolding a
-- concrete application alone would bypass the termination checker.
recursiveGuards :: TestTree
recursiveGuards = testGroup "recursive guards"
  [ testCase "and demands the left operand" $ reject leftAnd
  , testCase "or demands the left operand" $ reject leftOr
  , testCase "an earlier node on the right cannot guard the left" $ reject reusedTest
  , testCase "a strict use survives a constant result" $ reject sharedLeft
  , testCase "guarded recursion with a constant result" $ accept guardedLeft False
  , testCase "and skips the right operand" $ accept rightAnd False
  , testCase "or skips the right operand" $ accept rightOr True
  , testCase "and after simplification" $ accept foldedAnd False
  , testCase "or after simplification" $ accept foldedOr True
  , testCase "implication" $ accept implication True
  , testCase "bitwise and" $ accept maskAnd 0
  , testCase "bitwise or" $ accept maskOr 3
  ]
  where leftAnd, leftOr, rightAnd, rightOr :: SWord8 -> SBool
        leftAnd  = smtFunction "leftAnd"  $ \x -> leftAnd x .&& (x .< 1 .&& x .> 2)
        leftOr   = smtFunction "leftOr"   $ \x -> leftOr x  .|| (x .< 2 .|| x .> 0)
        rightAnd = smtFunction "rightAnd" $ \x -> (x .< 1 .&& x .> 2) .&& rightAnd x
        rightOr  = smtFunction "rightOr"  $ \x -> (x .< 2 .|| x .> 0) .|| rightOr x

        -- The test has a smaller node number than the call. Sorting the
        -- operands would make the call appear unreachable in the else branch.
        reusedTest :: SWord8 -> SBool
        reusedTest = smtFunction "reusedTest" $ \x -> let p = x .== 0 in ite p sTrue (reusedTest x .&& p)

        sharedLeft, guardedLeft :: SWord8 -> SBool
        sharedLeft = smtFunction "sharedLeft" $ \x ->
          let p = sharedLeft x in (p .&& sFalse) .|| (x .< 1 .&& x .> 2 .&& p)
        guardedLeft = smtFunction "guardedLeft" $ \x -> x .> 0 .&& (guardedLeft (x - 1) .&& sFalse)

        foldedAnd, foldedOr, implication :: SInteger -> SBool
        foldedAnd   = smtFunction "foldedAnd"   $ \x -> x ./= x .&& foldedAnd x
        foldedOr    = smtFunction "foldedOr"    $ \x -> x .== x .|| foldedOr x
        implication = smtFunction "implication" $ \x -> x .> 0 .=> implication (x - 1)

        maskAnd, maskOr :: SWord8 -> SWord8
        maskAnd = smtFunction "maskAnd" $ \x -> ite (x .== 0) 0 (maskAnd (x - 1) .&. 3)
        maskOr  = smtFunction "maskOr"  $ \x -> ite (x .== 0) 3 (maskOr  (x - 1) .|. 3)

        accept f expected = do
          assertIsSat $ \x -> x .== 3 .&& f x .== literal expected
          result <- timeout 1000000 (C.evaluate (unliteral (f 3) == Just expected))
          assert $ result == Just True

        reject :: (SWord8 -> SBool) -> Assertion
        reject f = do
          r <- C.try $ sat $ \x -> x .== 3 .&& f x
          case r of
            Left (e :: C.SomeException) | "Cannot determine a termination measure" `isInfixOf` show e -> pure ()
            _ -> assertFailure (show r)

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Recursive"
   [ recursiveGuards
   , testCase "recursive1"                $ assertIsThm $ \x -> mgcd    0 x .== x
   , testCase "recursive2"                $ assertIsThm $ \x -> mgcd    x 0 .== x
   , testCase "recursiveDyn1"             $ checkThm =<< mgcdDyn 0
   , testCase "recursiveDyn2"             $ checkThm =<< mgcdDyn 1
   , testCase "same descent for explicit, contract and mutual measures" $ do
       let single, contract, evenStep, oddStep :: SInteger -> SInteger
           step f n = ite (n .<= 0) 0 (1 + f (n - 1))
           single   = smtFunctionWithMeasure "singleStep" (abs, []) (step single)
           contract = smtFunctionWithContract "contractStep" (abs, \_ r -> r .>= 0, []) (step contract)
           evenStep = smtFunction "evenStep" (step oddStep)
           oddStep  = smtFunction "oddStep" (step evenStep)
       assertIsThm $ \n -> n .== 3 .=> sAnd [f n .== 3 | f <- [single, contract, evenStep]]
   , mutualMeasures
   , testGroup "measure tables"
       [ testCase "all on an arbitrary list" $ runSMT $ do
           -- Entering query mode checks termination and submits the definition.
           xs <- sList "xs" :: Symbolic (SList Integer)
           constrain $ L.all (\x -> select [1, 2, 3 :: SInteger] 0 x .>= 0) xs
           query (pure ())
       , testCase "all" $ assertIsThm $ do
           -- Keep the index symbolic, but avoid asking Z3 for induction on xs.
           setTimeOut 5000
           i  <- sInteger "i"
           xs <- sList "xs"
           constrain $ xs .== (i .: literal [0, 2, 3])
           pure $ L.all (\x -> select [1, 2, 3 :: SInteger] 0 x .>= 0) xs
       , testCase "map" $ assertIsSat $ \(xs :: SList Integer) ->
           L.map (select [10, 20, 30 :: SInteger] 0) xs .== literal [30, 10]
       , testCase "recursive" $ do
           let tsum :: SInteger -> SInteger
               tsum = smtFunction "tsum" $ \n -> ite (n .<= 0) 0 (select [1, 2, 3] 0 n + tsum (n-1))
           assertIsThm $ \i -> i .== 2 .=> tsum i .== 5
       , testCase "table controls the decrease" $ do
           let countdown :: SInteger -> SInteger
               countdown = smtFunctionWithMeasure "countdown" (abs, []) $ \n ->
                 let next = select [0, n-1, n-2] (n-1) n
                 in ite (n .<= 0) 0 (1 + countdown next)
           assertIsThm $ \i -> i .== 3 .=> countdown i .== 2
       , testCase "table can prevent a decrease" $ do
           let stuck :: SInteger -> SInteger
               stuck = smtFunctionWithMeasure "stuck" (abs, []) $ \n ->
                 let i = select [0, 2, 1 :: SInteger] 0 n
                 in ite (n .<= 0) 0 (1 + stuck (select [n-1, 0, n] (n-1) i))
           expectSBVError ["Termination measure does not strictly decrease"] $ sat $ \n -> stuck n .== 0
       , testCase "non-recursive" $ do
           let table :: SInteger -> SInteger
               table = smtFunction "table" $ select [1, 2, 3] 0
           assertIsThm $ table 1 .== 2
       ]
   , testCase "autoGuessInteger"          autoGuessInteger
   , testCase "autoGuessList"             autoGuessList
   , testCase "autoGuessStringMaximum" $ assertIsThm $ \(xs :: SList String) ->
       xs .== literal ["b", "ab"] .=> L.maximum xs .== literal "b"
   , testCase "autoGuessNoModel" $ do
       -- The first argument stays fixed. The search has to try the second.
       let f :: SInteger -> SInteger -> SInteger
           f   = smtFunction "countDown" $ \n m -> ite (m .<= 0) 0 (1 + f n (m - 1))
           cfg = z3{solver = (solver z3){preprocess = check}}
           check cmd | asksForModel = error "Requested a counterexample for a candidate measure"
                     | True         = preprocess (solver z3) cmd
             where asksForModel = T.pack "(get-value " `T.isPrefixOf` cmd || cmd == T.pack "(get-model)"
       checkThm =<< proveWith cfg (\n -> f n 2 .== 2)
   , testCase "autoGuessUnknown" $ do
       let f :: SInteger -> SInteger
           f   = smtFunction "unknownMeasure" $ \n -> ite (n .<= 0) 0 (1 + f (n - 1))
           cfg = z3{smtLib2Compliant = False, satCmd = "(echo \"unknown\")"}
       expectSBVError ["Cannot determine a termination measure"] $ satWith cfg $ \n -> f n .== 0
   , testCase "autoGuessFailCandidates"   autoGuessFailCandidates
   , testCase "autoGuessNoCandidates"     autoGuessNoCandidates
   , testCase "nonRecursiveNoMeasure"     nonRecursiveNoMeasure

   -- Test that an explicit measure that doesn't decrease is rejected
   , goldenCapturedIO "recursive3_badMeasure" $ \rf -> do
        let badSum :: SInteger -> SInteger
            badSum = smtFunctionWithMeasure "badSum" (\_ -> 1 :: SInteger, [])
                   $ \x -> ite (x .<= 0) 0 (x + badSum (x - 1))
        r <- C.try $ satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> badSum x .>= 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test that a failed measure check only reports on the recursive calls that are reached. There are two calls
   -- here, on different branches. The measure decreases for one and not for the other. The counterexample should
   -- name the failing call, and should not show the measure for the call that isn't made.
   , goldenCapturedIO "recursive29_badMeasureUnreached" $ \rf -> do
        let zigzag :: SInteger -> SInteger
            zigzag = smtFunctionWithMeasure "zigzag" (abs, [])
                   $ \x -> ite (x .<= 0) 0 (ite (x .> 10) (zigzag (x - 1)) (zigzag (x + 1)))
        r <- C.try $ satWith z3{redirectVerbose=Just rf} $
                \x -> zigzag x .>= 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- The same recursive call is used in both branches. The measure decreases in the first, but not in the second.
   , goldenCapturedIO "recursive31_sharedCall" $ \rf -> do
        let shared :: SInteger -> SInteger
            shared = smtFunctionWithMeasure "shared" (\x -> ite (x .> 0) x 0, [])
                   $ \x -> let r = shared (x - 1) in ite (x .> 0) r (r + 1)
        r <- C.try $ satWith z3{redirectVerbose=Just rf} $
                \x -> shared x .== shared x
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- The same recursive call is used in the condition of an if-then-else, and in a branch that can never be taken.
   , goldenCapturedIO "recursive32_sharedCallInCondition" $ \rf -> do
        let shared :: SInteger -> SInteger
            shared = smtFunction "sharedCond"
                   $ \x -> let r = shared (x + 1) in ite (abs r .>= 0) (1 + abs r) (ite (x .> 0 .&& x .< 0) r 0)
        r <- C.try $ satWith z3{redirectVerbose=Just rf} $
                \x -> shared x .== shared x
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- A function that is marked productive, but is not: The recursive call is an argument to append, not to cons.
   -- No list satisfies this definition, as it would have to be longer than itself. Used to be accepted, proving
   -- that the list has negative length.
   , goldenCapturedIO "recursive33_appendNotProductive" $ \rf -> do
        let grow :: SInteger -> SList Integer
            grow = smtProductiveFunction "grow" $ \n -> grow n L.++ L.singleton 1
        r <- C.try $ proveWith z3{redirectVerbose=Just rf} $
                \n -> L.length (grow n) .< 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- A function that is productive, producing an infinite list. No finite list satisfies this definition either,
   -- so it can only be used in TP, where the dependency is tracked. Used to be accepted, with the same result as above.
   , goldenCapturedIO "recursive34_productiveOutsideTP" $ \rf -> do
        let ones :: SInteger -> SList Integer
            ones = smtProductiveFunction "ones" $ \n -> n L..: ones n
        r <- C.try $ proveWith z3{redirectVerbose=Just rf} $
                \n -> L.length (ones n) .< 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Same as above, with an infinite enumeration, which is a productive function underneath.
   , goldenCapturedIO "recursive35_infiniteEnumOutsideTP" $ \rf -> do
        r <- C.try $ proveWith z3{redirectVerbose=Just rf} $
                \(n :: SInteger) -> L.length (L.enumFromThen n n) .< 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- A stepped enumeration is infinite if the step is zero. Here the bogus claim is about exactly that case, so
   -- it must be rejected. (No finite list can stand for the infinite one, so anything would be provable.)
   , goldenCapturedIO "recursive36_enumZeroStep" $ \rf -> captured rf $ proveWith z3{redirectVerbose=Just rf} $
        \(a :: SInteger) b c -> a .== b .=> L.length [sEnum|a, b .. c|] .< 0

   -- Satisfiability: The step might be zero, reject.
   , goldenCapturedIO "recursive37_enumMaybeZeroStep" $ \rf -> captured rf $ satWith z3{redirectVerbose=Just rf} $
        \(a :: SInteger) b c -> L.length [sEnum|a, b .. c|] .== 3

   -- The step cannot be zero, thanks to the constraint: Fine.
   , goldenCapturedIO "recursive38_enumNonZeroStepConstrained" $ \rf -> captured rf $ proveWith z3{redirectVerbose=Just rf} $ do
        a :: SInteger <- free "a"
        b             <- free "b"
        c             <- free "c"
        constrain $ a ./= b
        pure $ L.length [sEnum|a, b .. c|] .>= 0

   -- Only the constraints count, not the property: An implication is not enough.
   , goldenCapturedIO "recursive39_enumNonZeroStepImplied" $ \rf -> captured rf $ proveWith z3{redirectVerbose=Just rf} $
        \(a :: SInteger) b c -> a ./= b .=> L.length [sEnum|a, b .. c|] .>= 0

   -- Bounded types: [a, b ..] is infinite if a == b. Bogus claim first, then a good one.
   , goldenCapturedIO "recursive40_boundedEnumZeroStep" $ \rf -> captured rf $ proveWith z3{redirectVerbose=Just rf} $
        \(a :: SWord8) b -> a .== b .=> L.length [sEnum|a, b ..|] .< 0

   , goldenCapturedIO "recursive41_boundedEnumNonZeroStep" $ \rf -> captured rf $ proveWith z3{redirectVerbose=Just rf} $ do
        a :: SWord8 <- free "a"
        b           <- free "b"
        constrain $ a ./= b
        pure $ L.length [sEnum|a, b ..|] .>= 1

   -- This holds for all finite lists, but it diverges in Haskell if a == b. So, it must be rejected.
   , goldenCapturedIO "recursive44_enumUnguarded" $ \rf -> captured rf $ proveWith z3{redirectVerbose=Just rf} $
        \(a :: SInteger) b c -> L.length [sEnum|a, b .. c|] .>= 0

   -- Satisfiability, with the step ruled out by a constraint
   , goldenCapturedIO "recursive45_enumSatConstrained" $ \rf -> captured rf $ satWith z3{redirectVerbose=Just rf} $ do
        a :: SInteger <- free "a"
        b             <- free "b"
        c             <- free "c"
        constrain $ a .< b
        pure $ L.length [sEnum|a, b .. c|] .== 3

   -- Inside a lambda there is no way to check the step, so we reject
   , goldenCapturedIO "recursive42_enumInLambda" $ \rf -> captured rf $ proveWith z3{redirectVerbose=Just rf} $
        \(xs :: SList Integer) -> L.length (L.map (\x -> L.length [sEnum|x, x+x .. 10|]) xs) .>= 0

   -- Query mode, with the enumeration only showing up as an assumption
   , goldenCapturedIO "recursive43_enumAssumption" $ \rf -> captured rf $ runSMTWith z3{redirectVerbose=Just rf} $ do
        a :: SInteger <- free "a"
        b             <- free "b"
        c             <- free "c"
        query $ checkSatAssuming [L.length [sEnum|a, b .. c|] .== 3]

   -- Same as above, but with a contract. The contract trivially holds, so the result should not be shown either.
   , goldenCapturedIO "recursive30_badContractUnreached" $ \rf -> do
        let zigzag :: SInteger -> SInteger
            zigzag = smtFunctionWithContract "zigzagC" (abs, \_ _ -> sTrue, [])
                   $ \x -> ite (x .<= 0) 0 (ite (x .> 10) (zigzag (x - 1)) (zigzag (x + 1)))
        r <- C.try $ satWith z3{redirectVerbose=Just rf} $
                \x -> zigzag x .>= 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test that lexicographic measure auto-guess works for Ackermann (nested recursion)
   , goldenCapturedIO "recursive1_ack" $ \rf -> do
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \y r -> y .== (5 :: SInteger) .&& r .== ack 1 y
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test that explicit measure works for enumFromThenTo.down (descending enumeration)
   , goldenCapturedIO "recursive2_enum" $ \rf -> do
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> L.length [sEnum|(5::SInteger), 4 .. x|] .>= 0
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test that contract-based measure works for McCarthy91 (nested recursion)
   , goldenCapturedIO "recursive4_mcCarthy91" $ \rf -> do
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \n -> mcCarthy91 n .== (91 :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test that a bad contract is rejected (contract says result is always 0, which is wrong)
   , goldenCapturedIO "recursive5_badContract" $ \rf -> do
        let mc91bad :: SInteger -> SInteger
            mc91bad = smtFunctionWithContract "mc91bad"
                        ( \n -> 0 `smax` (101 - n)
                        , \_ r -> r .== 0
                        , []
                        )
                    $ \n -> ite (n .> 100) (n - 10) (mc91bad (mc91bad (n + 11)))
        r <- C.try $ satWith z3{verbose=True, redirectVerbose=Just rf} $
                \n -> mc91bad n .>= 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test that a true-but-useless contract is rejected (contract is trivially True,
   -- so the IH provides no information about recursive call results, and the measure
   -- decrease for the outer call can't be proven)
   , goldenCapturedIO "recursive6_uselessContract" $ \rf -> do
        let mc91triv :: SInteger -> SInteger
            mc91triv = smtFunctionWithContract "mc91triv"
                         ( \n -> 0 `smax` (101 - n)
                         , \_ _ -> sTrue
                         , []
                         )
                     $ \n -> ite (n .> 100) (n - 10) (mc91triv (mc91triv (n + 11)))
        r <- C.try $ satWith z3{verbose=True, redirectVerbose=Just rf} $
                \n -> mc91triv n .>= 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test that a productive function (guarded recursion) is accepted. Note that productive functions can only be
   -- used in TP, where they are taken on faith and the proof is qualified. See 'inTP'.
   , goldenCapturedIO "recursive7_productive" $ \rf -> do
        let rep :: SInteger -> SInteger -> SList Integer
            rep = smtProductiveFunction "rep" $ \n x ->
                    ite (n .<= 0) L.nil (x L..: rep (n - 1) x)
        inTP rf $ \(Forall @"n" n) (Forall @"x" x) -> n .> 0 .=> L.head (rep n x) .== x

   -- Test that a non-guarded function marked productive is rejected
   , goldenCapturedIO "recursive8_badProductive" $ \rf -> do
        let bad :: SInteger -> SInteger
            bad = smtProductiveFunction "bad" $ \n -> ite (n .== 0) 0 (1 + bad (n - 1))
        inTP rf $ \(Forall @"n" n) -> bad n .>= 0

   -- Test that a multi-arg productive function (guarded recursion) is accepted
   , goldenCapturedIO "recursive9_productive2" $ \rf -> do
        let countdown :: SInteger -> SList Integer
            countdown = smtProductiveFunction "countdown" $ \n ->
                          ite (n .<= 0) (L.singleton 0) (n L..: countdown (n - 1))
        inTP rf $ \(Forall @"n" n) -> n .> 0 .=> L.head (countdown n) .== n

   -- Test mutual recursion (2-way): mf calls mg, mg calls mf, neither is self-recursive.
   -- Guess a common measure and emit define-funs-rec.
   , goldenCapturedIO "recursive10_mutual" $ \rf -> do
        let mf :: SInteger -> SInteger
            mf = smtFunction "mf" $ \n -> ite (n .<= 0) 0 (1 + mg (n - 1))
            mg :: SInteger -> SInteger
            mg = smtFunction "mg" $ \n -> ite (n .<= 0) 0 (1 + mf (n - 1))
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> mf x .== (x :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test chain recursion (3-way): ca calls cb, cb calls cc, cc calls ca.
   -- Guess a common measure and emit define-funs-rec.
   , goldenCapturedIO "recursive11_chain" $ \rf -> do
        let ca :: SInteger -> SInteger
            ca = smtFunction "ca" $ \n -> ite (n .<= 0) 0 (1 + cb (n - 1))
            cb :: SInteger -> SInteger
            cb = smtFunction "cb" $ \n -> ite (n .<= 0) 0 (1 + cc (n - 1))
            cc :: SInteger -> SInteger
            cc = smtFunction "cc" $ \n -> ite (n .<= 0) 0 (1 + ca (n - 1))
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> ca x .== (x :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test bad mutual recursion: bf calls bg with (n+1), so no measure can decrease.
   , goldenCapturedIO "recursive12_badMutual" $ \rf -> do
        let bf :: SInteger -> SInteger
            bf = smtFunction "bf" $ \n -> ite (n .<= 0) 0 (1 + bg (n + 1))
            bg :: SInteger -> SInteger
            bg = smtFunction "bg" $ \n -> ite (n .<= 0) 0 (1 + bf (n - 1))
        r <- C.try $ satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> bf x .== (x :: SInteger)
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test mutual recursion with explicit measures: ef calls eg, eg calls ef, both decreasing.
   , goldenCapturedIO "recursive13_mutualMeasure" $ \rf -> do
        let ef :: SInteger -> SInteger
            ef = smtFunctionWithMeasure "ef" (abs, [])
               $ \n -> ite (n .<= 0) 0 (1 + eg (n - 1))
            eg :: SInteger -> SInteger
            eg = smtFunctionWithMeasure "eg" (abs, [])
               $ \n -> ite (n .<= 0) 0 (1 + ef (n - 1))
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> ef x .== (x :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test mutual recursion with explicit measure that fails: constant measure doesn't decrease.
   , goldenCapturedIO "recursive14_badMutualMeasure" $ \rf -> do
        let hf :: SInteger -> SInteger
            hf = smtFunctionWithMeasure "hf" (\_ -> 1 :: SInteger, [])
               $ \n -> ite (n .<= 0) 0 (1 + hg (n - 1))
            hg :: SInteger -> SInteger
            hg = smtFunctionWithMeasure "hg" (\_ -> 1 :: SInteger, [])
               $ \n -> ite (n .<= 0) 0 (1 + hf (n - 1))
        expectMeasureFailure rf hf

   -- Only xf supplies a measure. Both members use it.
   , goldenCapturedIO "recursive15_mixedMutualMeasure" $ \rf -> do
        let xf :: SInteger -> SInteger
            xf = smtFunctionWithMeasure "xf" (abs, [])
               $ \n -> ite (n .<= 0) 0 (1 + xg (n - 1))
            xg :: SInteger -> SInteger
            xg = smtFunction "xg"
               $ \n -> ite (n .<= 0) 0 (1 + xf (n - 1))
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> xf x .== (x :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test bad mixed mutual recursion: yf has explicit measure but yg calls yf with (n+1).
   -- Report the counterexample at yg without trying automatic measures.
   , goldenCapturedIO "recursive16_badMixedMutualMeasure" $ \rf -> do
        let yf :: SInteger -> SInteger
            yf = smtFunctionWithMeasure "yf" (abs, [])
               $ \n -> ite (n .<= 0) 0 (1 + yg (n - 1))
            yg :: SInteger -> SInteger
            yg = smtFunction "yg"
               $ \n -> ite (n .<= 0) 0 (1 + yf (n + 1))
        expectMeasureFailure rf yf

   -- Test 3-way chain with explicit measures: da calls db, db calls dc, dc calls da, all with abs measure.
   , goldenCapturedIO "recursive17_chainMeasure" $ \rf -> do
        let da :: SInteger -> SInteger
            da = smtFunctionWithMeasure "da" (abs, [])
               $ \n -> ite (n .<= 0) 0 (1 + db (n - 1))
            db :: SInteger -> SInteger
            db = smtFunctionWithMeasure "db" (abs, [])
               $ \n -> ite (n .<= 0) 0 (1 + dc (n - 1))
            dc :: SInteger -> SInteger
            dc = smtFunctionWithMeasure "dc" (abs, [])
               $ \n -> ite (n .<= 0) 0 (1 + da (n - 1))
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> da x .== (x :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test mutual recursion with different arg types: tf takes Integer, tg takes a list.
   -- Auto-guess fails because no single measure applies to both signatures.
   , testCase "diffTypeMutual" $ do
        let tf :: SInteger -> SInteger
            tf = smtFunction "tf" $ \n -> ite (n .<= 0) 0 (1 + tg (L.singleton n))
            tg :: SList Integer -> SInteger
            tg = smtFunction "tg" $ \xs -> ite (L.null xs) 0 (tf (L.head xs - 1))
        r <- C.try $ sat $ \(x :: SInteger) -> tf x .== 0
        case r of
          Left (e :: C.SomeException) -> if "Cannot determine a termination measure" `isInfixOf` show e
                                            then pure ()
                                            else assertFailure $ "Unexpected exception: " ++ show e
          Right _                     -> assertFailure "Expected error for different-type mutual recursion"

   -- Test self-recursive + mutual: sf calls itself AND sg. Both paths should be checked.
   , goldenCapturedIO "recursive19_selfAndMutual" $ \rf -> do
        let sf :: SInteger -> SInteger
            sf = smtFunction "sf" $ \n -> ite (n .<= 0) 0 (sf (n - 1) + sg (n - 1))
            sg :: SInteger -> SInteger
            sg = smtFunction "sg" $ \n -> ite (n .<= 0) 0 (1 + sf (n - 1))
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> sf x .== (x :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test all-self-recursive mutual group with bad cross-calls:
   -- bf and bg both self-recurse (n-1), but cross-call with (n+1).
   -- Self calls decrease, but the group check must catch the bad cross-calls.
   , goldenCapturedIO "recursive21_allSelfBadCross" $ \rf -> do
        let bf :: SInteger -> SInteger
            bf = smtFunction "bf21" $ \n -> ite (n .<= 0) 0 (bf (n - 1) + bg (n + 1))
            bg :: SInteger -> SInteger
            bg = smtFunction "bg21" $ \n -> ite (n .<= 0) 0 (bg (n - 1) + bf (n + 1))
        r <- C.try $ satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> bf x .== (x :: SInteger)
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test all-self-recursive mutual group with good cross-calls and explicit measures:
   -- Both bf and bg self-recurse and cross-call with (n-1). User-provided abs measure works.
   , goldenCapturedIO "recursive22_allSelfGoodCross" $ \rf -> do
        let bf :: SInteger -> SInteger
            bf = smtFunctionWithMeasure "bf22" (abs, []) $ \n -> ite (n .<= 0) 0 (bf (n - 1) + bg (n - 1))
            bg :: SInteger -> SInteger
            bg = smtFunctionWithMeasure "bg22" (abs, []) $ \n -> ite (n .<= 0) 0 (bg (n - 1) + bf (n - 1))
        m <- satWith z3{verbose=True, redirectVerbose=Just rf} $
                \x -> bf x .== (x :: SInteger)
        appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test mutual recursion via TP proofs (exercises checkNewMeasures in Kernel.hs)
   , goldenCapturedIO "recursive20_mutualTP" $ \rf -> do
        let cfg = z3{verbose=True, redirectVerbose=Just rf}
            mf :: SInteger -> SInteger
            mf = smtFunction "mf_tp" $ \n -> ite (n .<= 0) 0 (1 + mg (n - 1))
            mg :: SInteger -> SInteger
            mg = smtFunction "mg_tp" $ \n -> ite (n .<= 0) 0 (1 + mf (n - 1))
        _ <- runTPWith cfg $
                lemma "mutual_at_0"
                      (\(Forall @"n" n) -> n .== 0 .=> mf n .== 0)
                      []
        pure ()

   -- Test mutual productive functions (guarded cross-calls): pf and pg build lists via each other.
   , goldenCapturedIO "recursive23_mutualProductive" $ \rf -> do
        let pf :: SInteger -> SList Integer
            pf = smtProductiveFunction "pf23" $ \n ->
                   ite (n .<= 0) (L.singleton 0) (n L..: pg (n - 1))
            pg :: SInteger -> SList Integer
            pg = smtProductiveFunction "pg23" $ \n ->
                   ite (n .<= 0) (L.singleton 0) (n L..: pf (n - 1))
        inTP rf $ \(Forall @"n" n) -> n .> 0 .=> L.head (pf n) .== n

   -- Test mutual productive functions with unguarded cross-call: bad_pg calls bad_pf without a constructor guard.
   , goldenCapturedIO "recursive24_badMutualProductive" $ \rf -> do
        let bad_pf :: SInteger -> SList Integer
            bad_pf = smtProductiveFunction "bad_pf" $ \n ->
                       ite (n .<= 0) (L.singleton 0) (n L..: bad_pg (n - 1))
            bad_pg :: SInteger -> SList Integer
            bad_pg = smtProductiveFunction "bad_pg" $ \n ->
                       ite (n .<= 0) (L.singleton 0) (bad_pf (n - 1))  -- not guarded!
        inTP rf $ \(Forall @"n" n) -> n .> 0 .=> L.head (bad_pf n) .== n

   -- Test that smtFunctionWithContract in a mutual group is rejected.
   , goldenCapturedIO "recursive25_contractMutualRejected" $ \rf -> do
        let cf :: SInteger -> SInteger
            cf = smtFunctionWithContract "cf_mut"
                   ( \n -> 0 `smax` (101 - n)
                   , \_ r -> r .== 91
                   , []
                   )
                 $ \n -> ite (n .> 100) (n - 10) (cg (n + 11))
            cg :: SInteger -> SInteger
            cg = smtFunction "cg_mut" $ \n -> ite (n .<= 0) 0 (1 + cf (n - 1))
        r <- C.try $ satWith z3{verbose=True, redirectVerbose=Just rf} $
                \(n :: SInteger) -> cf n .== 0
        case r of
          Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
          Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

   -- Test productive function that is both self-recursive and has cross-refs.
   -- spf calls itself AND spg, both guarded by L..:
   , goldenCapturedIO "recursive26_selfAndMutualProductive" $ \rf -> do
        let spf :: SInteger -> SList Integer
            spf = smtProductiveFunction "spf26" $ \n ->
                    ite (n .<= 0) (L.singleton 0)
                        (ite (sMod n 2 .== 0) (n L..: spf (n - 1))
                                              (n L..: spg (n - 1)))
            spg :: SInteger -> SList Integer
            spg = smtProductiveFunction "spg26" $ \n ->
                    ite (n .<= 0) (L.singleton 0) (n L..: spf (n - 1))
        -- Expose the positive argument in a calculation. Z3 5.5.0
        -- stalls on the directly quantified version of this same lemma.
        captured rf $ runTPWith z3{verbose=True, redirectVerbose=Just rf} $
          calc "property" (\(Forall @"n" n) -> n .> 0 .=> L.head (spf n) .== n) $
            \n -> [n .> 0] |- L.head (spf n)
                          =: n
                          =: qed

   -- Test 3-way mutually-recursive productive streams.
   -- pa -> pb -> pc -> pa, all guarded by L..:
   , goldenCapturedIO "recursive27_mutualProductive3" $ \rf -> do
        let pa :: SInteger -> SList Integer
            pa = smtProductiveFunction "pa27" $ \n ->
                   ite (n .<= 0) (L.singleton 0) (n L..: pb (n - 1))
            pb :: SInteger -> SList Integer
            pb = smtProductiveFunction "pb27" $ \n ->
                   ite (n .<= 0) (L.singleton 0) ((n * 10) L..: pc (n - 1))
            pc :: SInteger -> SList Integer
            pc = smtProductiveFunction "pc27" $ \n ->
                   ite (n .<= 0) (L.singleton 0) ((n * 100) L..: pa (n - 1))
        inTP rf $ \(Forall @"n" n) -> n .> 0 .=> L.head (pa n) .== n

   -- Test smtFunctionNoTermination: proofs show [Modulo: <name> termination]
   , goldenCapturedIO "recursive28_noTermCheck" $ \rf -> do
        let f :: SInteger -> SInteger
            f = smtFunctionNoTermination "ntc28" $ \n -> ite (n .<= 0) 0 (1 + f (n - 1))
        p <- runTPWith z3{verbose=True, redirectVerbose=Just rf} $
                lemma "ntc_at_5"
                      (\(Forall @"n" n) -> n .== 5 .=> f n .== 5)
                      []
        appendFile rf (show p ++ "\n")
   ]

-- | Record the counterexample and fail even on a gold refresh if SBV accepts the measure.
expectMeasureFailure :: FilePath -> (SInteger -> SInteger) -> IO ()
expectMeasureFailure rf f = do
   r <- C.try $ satWith z3{verbose=True, redirectVerbose=Just rf} $ \x -> f x .== x
   case r of
     Left (C.ErrorCall msg) -> appendFile rf ("\nEXCEPTION:\n" ++ msg)
     Right m                -> assertFailure $ "Accepted a bad termination measure: " ++ show m

-- | Run the action, and record the result or the exception in the gold file
captured :: Show a => FilePath -> IO a -> IO ()
captured rf act = do
   r <- C.try act
   case r of
     Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
     Right m                     -> appendFile rf ("\nRESULT:\n" ++ show m ++ "\n")

-- | Productive functions can only be used in TP proofs. Prove the given property as a lemma, and record
-- either the proof (which shows what it depends on), or the reason for its rejection.
inTP :: (Proposition a, Typeable a) => FilePath -> a -> IO ()
inTP rf prop = do
   r <- C.try $ runTPWith z3{verbose=True, redirectVerbose=Just rf} $ lemma "property" prop []
   case r of
     Left (e :: C.SomeException) -> appendFile rf ("\nEXCEPTION:\n" ++ show e ++ "\n")
     Right p                     -> appendFile rf ("\nRESULT:\n" ++ show p ++ "\n")
