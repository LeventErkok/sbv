-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.TPSoundness
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Attempts at fooling TP into proving a false theorem: All horses are the same
-- color, i.e., all the elements of any list of integers are equal. Each test here
-- is an exploit that used to get a @[Proven]@ out of SBV for this claim, without
-- using sorry, axioms, quick-check, or unchecked termination. They must all be
-- either rejected, or come out as not trusted, i.e., modulo an assumption.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE OverloadedLists     #-}
{-# LANGUAGE QuasiQuotes         #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeAbstractions    #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.TPSoundness(tests) where

import Utils.SBVTestFramework

import Data.SBV.TP
import Data.SBV.Control (SMTOption(SetTimeOut))

import Prelude hiding (length, null, enumFrom)

import Data.SBV.List (length, null)
import qualified Data.SBV.List as L ((++), singleton)
import Data.SBV.Tuple ((^.), _1)

import Control.Exception (try, throw, throwIO, Exception, ErrorCall(..), SomeException)
import Control.Monad.Trans (liftIO)
import Data.IORef        (newIORef, readIORef, writeIORef)
import Data.List         (isInfixOf, isPrefixOf)
import Data.Typeable     (Typeable)
import Language.Haskell.TH (lookupValueName)
import qualified Language.Haskell.TH as TH

-- | Run an exploit. The gold file should show SBV rejecting it, or at least not trusting the result. The exploit
-- receives a function to prepare the solvers it wants to use, so that all the output lands in the gold file.
exploit :: Typeable a => TestName -> ((SMTConfig -> SMTConfig) -> TP (Proof a)) -> TestTree
exploit nm prf = goldenCapturedIO nm $ \rf -> do
   let using cfg = cfg { redirectVerbose = Just rf }
   res <- try $ runTPWith (using z3) (prf using)
   appendFile rf $ case res of
                     Left (ErrorCall msg) -> "\nREJECTED:\n" ++ msg ++ "\n"
                     Right p
                       | "[Proven]" `isPrefixOf` show p -> "\nSBV WAS FOOLED: " ++ show p ++ "\n"
                       | True                           -> "\nNOT TRUSTED:\n"    ++ show p ++ "\n"

-- Test suite
tests :: TestTree
tests = testGroup "Basics.TPSoundness"
   [ exploit "tpSound_cacheClash"          cacheClash
   , goldenString "tpSound_recallPartialMeasure" $ do
        result <- try $ runTPWith (tpQuiet True z3) recallPartialMeasure
        case result of
          Left (ErrorCall msg) -> pure msg
          Right p              -> error $ "Accepted a non-terminating definition: " ++ show p
   , exploit "tpSound_terminationClash"    terminationClash
   , exploit "tpSound_circularMeasure"     circularMeasure
   , exploit "tpSound_circularHelper"      circularHelper
   , exploit "tpSound_circularHelperWith"  circularHelperWith
   , exploit "tpSound_uncheckedInMeasure"  uncheckedInMeasure
   , exploit "tpSound_noTermInMeasure"     noTermInMeasure
   , exploit "tpSound_sorryHelper"         sorryHelper
   , measureTrust
   , exploit "tpSound_falseContract"       falseContract
   , exploit "tpSound_infiniteList"        infiniteList
   , exploit "tpSound_infiniteViaRecall"   infiniteViaRecall
   , exploit "tpSound_unguarded"           unguarded
   , exploit "tpSound_infiniteInMeasure"   infiniteInMeasure
   , exploit "tpSound_sharedCall"          sharedCall
   , exploit "tpSound_binderCapture"       binderCapture
   , exploit "tpSound_someNameClash"       someNameClash
   , exploit "tpSound_cacheKindClash"      cacheKindClash
   , exploit "tpSound_dryRunException"     dryRunException
   , exploit "tpSound_dryRunIORef"         dryRunIORef
   , exploit "tpSound_inductBase"          inductBase
   , exploit "tpSound_inductBaseArg"       inductBaseArg
   , exploit "tpSound_inductBasePair"      inductBasePair
   , exploit "tpSound_inductBaseScope"     inductBaseScope
   , exploit "tpSound_hypothesisLeak"      hypothesisLeak
   , testCase "tpSound_hypothesisAtLeak"   hypothesisAtLeak
   , testCase "tpSound_inductionDischargesOnlyHypothesis" $ do
        p <- runTPWith (tpQuiet True z3) $ do
               h <- axiom "external" sTrue
               induct "lengthNonNegative" (\(Forall @"xs" (xs :: SList Integer)) -> length xs .>= 0) $
                 \ih (_, xs) -> [] |- sTrue
                                   ?? ih
                                   ?? h
                                   =: length xs .>= 0
                                   =: qed
        show (rootOfTrust p) == "Just [Axiom external]" @? show p
   , testCase "tpSound_hypothesisAtLocal" $ do
        p <- runTPWith (tpQuiet True z3)
           $ induct "lengthBound" (\(Forall @"xs" (xs :: SList Integer)) (Forall @"a" (a :: SInteger)) -> a .<= a + length xs) $
             \ih (_, xs) a -> [] |- sTrue
                                 ?? ih `at` Inst @"a" a
                                 =: a .<= a + length xs
                                 =: qed
        case rootOfTrust p of
          RootOfTrust Nothing -> pure ()
          other               -> error $ "Unexpected dependency: " ++ show other
   , exploit "tpSound_hypothesisInMeasure" hypothesisInMeasure
   , exploit "tpSound_appendNotGuarded"    appendNotGuarded
   , exploit "tpSound_quantifiedRational"  quantifiedRational
   , testCase "tpSound_quantifiedRationalGuard" $ do
        script <- generateSMTBenchmarkSat $ quantifiedBool rationalGoal
        any (\l -> "(exists " `isInfixOf` l && "(sbv.rat.isRational " `isInfixOf` l) (lines script) @? script
   , exploit "tpSound_quantifiedChar"      quantifiedChar
   , exploit "tpSound_quantifiedNested"    quantifiedNested
   , exploit "tpSound_rationalAssumed"     rationalAssumed
   , exploit "tpSound_hypothesisDisplay"   hypothesisDisplay
   , exploit "tpSound_axiomDirect"         axiomDirect
   , exploit "tpSound_axiomIndirect"       axiomIndirect
   , exploit "tpSound_hiddenInArray"       hiddenInArray
   , exploit "tpSound_hiddenInArrayMsr"    hiddenInArrayMsr
   , exploit "tpSound_hiddenViaHelper"     hiddenViaHelper
   , exploit "tpSound_hiddenInQuantifier"  hiddenInQuantifier
   -- Either the constructor or record update would allow an unchecked termination axiom.
   , testCase "tpSound_measureHelperConstructor" $
        $(lookupValueName "MeasureHelper" >>= maybe [| True |] (const [| False |])) @? "MeasureHelper constructor is public"
   , testCase "tpSound_measureHelperField" $
        $(lookupValueName "runMeasureHelper" >>= maybe [| True |] (const [| False |])) @? "runMeasureHelper field is public"
   -- A record update p { proofOf = proofOf p } or coerce could change the proposition.
   , testCase "tpSound_proofField" $
        $(do TH.TyConI (TH.NewtypeD _ _ _ _ con _) <- TH.reify ''Proof
             case con of
               TH.RecC _ fields | any (\(n, _, _) -> n == 'proofOf) fields -> [| False |]
               _ -> [| True |]) @? "proofOf is an updatable record field"
   , testCase "tpSound_proofRole" $
        $(do roles <- TH.reifyRoles ''Proof
             if roles == [TH.NominalR] then [| True |] else [| False |]) @? "Proof allows coercing the proposition"
   ]

-- | Are all the elements of the list the same?
allSame :: SList Integer -> SBool
allSame = smtFunction "allSame"
        $ \xs -> [sCase| xs of
                    []         -> sTrue
                    [_]        -> sTrue
                    a : b : cs -> a .== b .&& allSame (b .: cs)
                 |]

-- | The type of the false theorem.
type Horses = Forall "xs" [Integer] -> SBool

-- | Once we have a proof of falsehood, the false theorem follows.
horses :: Proof a -> TP (Proof Horses)
horses oops = lemma "allHorsesAreTheSameColor"
                    (\(Forall xs) -> allSame xs)
                    [proofOf oops]

-- | The proof cache used by 'recall' used to fingerprint a proposition by its expression DAG only, in which
-- a call to a defined function is recorded by the name of the function. Two functions that share a name are flagged
-- if they meet in the same solver session, but each lemma runs in its own session. So we prove a triviality about
-- an impostor @allSame@ that always returns true, and then 'recall' the real thing.
cacheClash :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
cacheClash _ = do
   let impostor :: SList Integer -> SBool
       impostor = smtFunction "allSame" $ const sTrue

   _ <- lemma "harmless"
              (\(Forall @"xs" xs) -> impostor xs)
              []

   recall $ lemma "allHorsesAreTheSameColor"
                  (\(Forall @"xs" xs) -> allSame xs)
                  []

-- | The cross-reference to g passes the mutual recursion check, but f
-- still calls itself on the same argument. When recall retries the lemma
-- after that failure, it must check f again.
recallPartialMeasure :: TP (Proof (Forall "x" Integer -> SBool))
recallPartialMeasure = recall $ lemma "atZero" (\(Forall x) -> x .== 0 .=> f x .== 0) []
  where f, g :: SInteger -> SInteger
        f = smtFunction "f" $ \x -> ite (x .<= 0) 0 (g x + f x)
        g = smtFunction "g" $ \x -> x + 1

-- | Once a function is proven terminating, SBV remembers this by the name of the function, for the rest
-- of the run. A later lemma that used a different function with the same name used to skip the termination check.
-- So we first use a terminating function named @f@, and then a non-terminating one with the same name, whose
-- definition is inconsistent. See 'falseFrom'.
terminationClash :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
terminationClash using = do
   let good, evil :: SInteger -> SInteger
       good = smtFunction "f" $ \x -> ite (x .<= 0) 0 (good (x - 1))
       evil = smtFunction "f" $ \x -> 1 + abs (evil (x + 1))

       c = using cvc5

   _ <- lemmaWith c "harmless"
                  (\(Forall @"x" x) -> good x .>= 0 .|| good x .< 0)
                  []

   oops <- falseFrom c evil

   horses oops

-- | The type of falsehood.
type Falsehood = Forall "b" Integer -> SBool

-- | Derive falsehood from a function that satisfies the equation @f x = 1 + abs (f (x + 1))@. No such function
-- exists: The equation says @f@ is always positive, and goes down by one each time we go up by one. So, going up
-- by @f b@ gets us to zero. Most of the exploits below are different ways of sneaking such a definition past
-- the termination checker.
falseFrom :: SMTConfig -> (SInteger -> SInteger) -> TP (Proof Falsehood)
falseFrom c f = do
   pos <- lemmaWith c "pos"
                    (\(Forall @"x" x) -> f x .>= 1)
                    []

   stp <- lemmaWith c "step"
                    (\(Forall @"x" x) -> f (x + 1) .== f x - 1)
                    [proofOf pos]

   lin <- inductWith c "lin"
                     (\(Forall @"n" n) (Forall @"b" b) -> n .>= 0 .=> f (b + n) .== f b - n) $
                     \ih n b -> [n .>= 0] |- f (b + (n + 1))
                                          =: f ((b + n) + 1)
                                          ?? stp `at` Inst @"x" (b + n)
                                          =: f (b + n) - 1
                                          ?? ih `at` Inst @"b" b
                                          =: f b - (n + 1)
                                          =: qed

   calcWith c "false"
            (\(Forall @"b" (_ :: SInteger)) -> sFalse) $
            \b -> [] |- sTrue
                     ?? pos `at` Inst @"x" b
                     ?? pos `at` Inst @"x" (b + f b)
                     ?? lin `at` (Inst @"n" (f b), Inst @"b" b)
                     =: sFalse
                     =: qed

-- | The measure of a function used to be allowed to refer to the function itself. During the measure check,
-- the recursive call in the body was then linked to the very function mentioned in the measure, whose defining
-- equation made the check go through: The function was used to establish its own termination.
circularMeasure :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
circularMeasure using = falseFrom (using cvc5) circ >>= horses
  where circ :: SInteger -> SInteger
        circ = smtFunctionWithMeasure "circ" (abs . circ, [])
             $ \x -> 1 + abs (circ (x + 1))

-- | A measure helper used to be allowed to be about the function whose termination it helps establish.
-- While the helper was being proven, the termination check of the function was suspended, and the function
-- was available with its defining equation. So the helper could prove anything about a non-terminating
-- function, including falsehood, which then made the measure check go through.
circularHelper :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
circularHelper using = falseFrom c loopy >>= horses
  where c = using cvc5

        loopy :: SInteger -> SInteger
        loopy = smtFunctionWithMeasure "loopy" (abs, [measureLemma (falseFrom c loopy)])
              $ \x -> 1 + abs (loopy (x + 1))

-- | Same as 'circularHelper', but with the helper proven by a solver of its own choosing. This used to lose track
-- of the fact that we were in the middle of a termination check, and loop forever. Make sure it's rejected.
circularHelperWith :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
circularHelperWith using = falseFrom c loopy >>= horses
  where c = using cvc5

        loopy :: SInteger -> SInteger
        loopy = smtFunctionWithMeasure "loopyWith" (abs, [measureLemmaWith c (falseFrom c loopy)])
              $ \x -> 1 + abs (loopy (x + 1))

-- | Functions that were only used in a measure never had their termination checked. So, the measure
-- could be defined in terms of a second non-terminating function, whose inconsistent definition
-- made the measure check go through.
uncheckedInMeasure :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
uncheckedInMeasure using = falseFrom (using cvc5) f >>= horses
  where other, f :: SInteger -> SInteger
        other = smtFunction "other" $ \x -> 1 + abs (other (x + 1))

        f = smtFunctionWithMeasure "leansOnOther" (abs . other, [])
          $ \x -> 1 + abs (f (x + 1))

-- | Same as 'uncheckedInMeasure', except the second function is explicitly marked as not checked for
-- termination. Using such a function in a proof makes the result conditional, but using it in a measure
-- used to leave no trace.
noTermInMeasure :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
noTermInMeasure using = falseFrom (using cvc5) f >>= horses
  where other, f :: SInteger -> SInteger
        other = smtFunctionNoTermination "otherNoTerm" $ \x -> 1 + abs (other (x + 1))

        f = smtFunctionWithMeasure "leansOnNoTerm" (abs . other, [])
          $ \x -> 1 + abs (f (x + 1))

-- | A measure helper proven by 'sorry' used to be accepted as an axiom for the measure check, and the
-- function was then reported as terminating, with no trace of the 'sorry'.
sorryHelper :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
sorryHelper using = falseFrom (using cvc5) f >>= horses
  where f :: SInteger -> SInteger
        f = smtFunctionWithMeasure "sorryHelped" (abs, [measureLemma cheat])
          $ \x -> 1 + abs (f (x + 1))

        cheat :: TP (Proof Falsehood)
        cheat = lemma "cheat" (\(Forall @"b" (_ :: SInteger)) -> sFalse) [sorry]

-- | Strong induction can record assumptions used to justify the measure.
-- A function's termination check, on the other hand, must be unconditional.
measureTrust :: TestTree
measureTrust = testGroup "tpSound_measureTrust"
   [ testCase "sorry" $ do
        p <- runTPWith cfg $ falseAll sorry
        show (rootOfTrust p) == "Just [sorry]" @? show p
   , testCase "indirect axiom" $ do
        p <- runTPWith cfg $ cheat >>= falseAll . proofOf
        show (rootOfTrust p) == "Just [Axiom bad]" @? show p
   , testCase "dry run" $ do
        res <- try $ runTPWith cfg $ lemma "oops" sFalse [] >>= liftIO . throwIO . Leak
        case res of
          Left (Leak p) -> expectSBVError ["Unproven results are used as proofs: oops"] $
                              runTPWith cfg $ falseAll (proofOf p)
          Right ()      -> error "The dry-run proof did not leak."
   , testCase "measureLemma" $
        expectSBVError ["measureLemma: Measure helper is not fully proven", "Relies on: Axiom bad"] $
          runTPWith cfg $ falseFrom cvc5 (evil (measureLemma cheat)) >>= horses
   , testCase "measureLemmaWith" $
        expectSBVError ["measureLemmaWith: Measure helper is not fully proven", "Relies on: Axiom bad"] $
          runTPWith cfg $ falseFrom cvc5 (evil (measureLemmaWith z3 bad)) >>= horses
   , testCase "mutual measure helper" $ do
        let f, g :: SInteger -> SInteger
            f = smtFunction "mutualF" $ \n -> ite (n .<= 0) 0 (g (n - 1))
            g = smtFunctionWithMeasure "mutualG" (abs, [measureLemma cheat]) $ \n -> ite (n .<= 0) 0 (f (n - 1))
        expectSBVError ["measureLemma: Measure helper is not fully proven", "Relies on: Axiom bad"] $
          runTPWith cfg $ lemma "mutual" (\(Forall @"n" n) -> n .== 0 .=> f n .== 0) []
   , testCase "proven helper available across the group" $ do
        -- f supplies the helper, but g needs it to justify the call back to f.
        let prev, f, g :: SInteger -> SInteger
            prev = smtFunction "prev" $ \n -> n - 1
            good = lemma "previous" (\(Forall @"n" n) -> prev n .== n - 1) []
            f    = smtFunctionWithMeasure "withHelp" (abs, [measureLemma good]) $ \n -> ite (n .<= 0) 0 (1 + g (n - 1))
            g    = smtFunction "needsHelp" $ \n -> ite (n .<= 0) 0 (1 + f (prev n))
        assertIsThm $ \n -> n .== 3 .=> f n .== 3
   , testCase "helper refers to another member" $ do
        let f, g :: SInteger -> SInteger
            f = smtFunctionWithMeasure "helperF" (abs, [measureLemma circular]) $ \n -> ite (n .<= 0) 0 (g (n - 1))
            g = smtFunction "helperG" $ \n -> ite (n .<= 0) 0 (f (n - 1))
            circular = lemma "baseCase" (\(Forall @"n" n) -> n .== 0 .=> g n .== 0) []
        expectSBVError ["Circular termination argument", "helperG"] $ satWith cfg $ \n -> f n .== 0
   , testCase "productivity cannot discharge an explicit measure" $ do
        let f, g :: SInteger -> SList Integer
            f = smtFunctionWithMeasure "mixF" (const (1 :: SInteger), []) $ \n -> ite (n .<= 0) (L.singleton 0) (n .: g (n-1))
            g = smtProductiveFunction "mixG" $ \n -> ite (n .<= 0) (L.singleton 0) (n .: f (n-1))
            check :: (SInteger -> SList Integer) -> Assertion
            check h = expectSBVError ["Termination measure does not strictly decrease", "mixF"] $
                        runTPWith cfg $ lemma "mixed" (\(Forall @"n" n) -> n .> 0 .=> length (h n) .> 0) []
        check g
        check f
   , testCase "proven helper" $ do
        let good = lemma "nonNegative" (\(Forall @"n" (n :: SInteger)) -> abs n .>= 0) []
            count :: SInteger -> SInteger
            count = smtFunctionWithMeasure "count" (abs, [measureLemma good]) $
                      \n -> ite (n .<= 0) 0 (1 + count (n - 1))
        p <- runTPWith cfg $ do
               h <- good
               sInduct "absBound" (\(Forall @"n" (n :: SInteger)) -> abs n .>= n) (abs, [proofOf h]) $
                 \_ _ -> [] |- sTrue =: qed
        show (rootOfTrust p) == "Nothing" @? show p
        assertIsThm $ \n -> n .== 1 .=> count n .== 1
   ]
 where cfg = tpQuiet True z3

       -- With an unbounded measure we can invoke the hypothesis at n-1 forever.
       falseAll h = sInduct "falseAll" (\(Forall @"n" (n :: SInteger)) -> n .== n + 1) (id, [h]) $
                      \ih n -> [] |- sTrue
                                  ?? ih `at` Inst @"n" (n - 1)
                                  =: sFalse
                                  =: qed

       bad = axiom "bad" (\(Forall @"z" (z :: SInteger)) -> z .== z + 1)

       cheat :: TP (Proof Falsehood)
       cheat = do a <- bad
                  lemma "cheat" (\(Forall _) -> sFalse) [proofOf a]

       evil :: MeasureHelper -> SInteger -> SInteger
       evil helper = f
         where f = smtFunctionWithMeasure "evil" (abs, [helper]) $ \x -> 1 + abs (f (x + 1))

-- | The contract of a function used to be assumed for the results of all recursive calls, regardless of
-- whether the call was on a smaller input. So, a contract that no function can satisfy made
-- the whole check vacuous.
falseContract :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
falseContract using = falseFrom (using cvc5) f >>= horses
  where f :: SInteger -> SInteger
        f = smtFunctionWithContract "falseContract" (\_ -> 0 :: SInteger, \_ _ -> sFalse, [])
          $ \x -> 1 + abs (f (x + 1))

-- | Productive (corecursive) definitions denote infinite lists, but the lists SBV works with are finite: The
-- length of a list is an integer. So the defining equation of the library function @[n ..]@ cannot be satisfied.
-- We prove that @[n ..]@ is at least as long as any integer, in particular it is longer than itself.
-- Such functions used to be reported as proven productive, with nothing to indicate that the results that
-- depend on them cannot be trusted.
infiniteList :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
infiniteList using = do
   let from :: SInteger -> SList Integer
       from = enumFrom

   fromLen <- inductWith (using cvc5) "fromLen"
                 (\(Forall @"m" m) (Forall @"n" n) -> length (from n) .>= m) $
                 \ih m n -> [] |- length (from n) .>= m + 1
                               =: length (n .: from (n + 1)) .>= m + 1
                               ?? ih `at` Inst @"n" (n + 1)
                               =: sTrue
                               =: qed

   oops <- calc "false"
                (\(Forall @"n" (_ :: SInteger)) -> sFalse) $
                \n -> [] |- sTrue
                         ?? fromLen `at` (Inst @"m" (length (from n) + 1), Inst @"n" n)
                         =: sFalse
                         =: qed

   horses oops

-- | Same as 'infiniteList', but we go through the proof cache. The result must still not be trusted.
infiniteViaRecall :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
infiniteViaRecall using = do
   oops <- recall (infiniteList using)

   lemma "again"
         (\(Forall @"xs" xs) -> allSame xs)
         [proofOf oops]

-- | A function that is not productive under any reading: The recursive call is at the same argument, and
-- its result is inspected to decide what to return. It says: I am empty exactly when I am not empty. The
-- guardedness check accepts it, because it only requires that some consumer of the recursive call is a
-- constructor, and the otherwise irrelevant @n .: r@ fits the bill.
unguarded :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
unguarded using = do
   let liar :: SInteger -> SList Integer
       liar = smtProductiveFunction "liar"
            $ \n -> let r = liar n
                    in ite (null r .&& length (n .: r) .> 0) [1] []

   oops <- calcWith (using cvc5) "false"
                (\(Forall @"n" (_ :: SInteger)) -> sFalse) $
                \n -> [] |- null (liar n)
                         =: null (ite (null (liar n) .&& length (n .: liar n) .> 0) [1] ([] :: SList Integer))
                         =: sNot (null (liar n))
                         =: qed

   horses oops

-- | A productive function in a measure. Nothing that we take on faith can be used in a termination argument.
infiniteInMeasure :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
infiniteInMeasure using = falseFrom (using cvc5) f >>= horses
  where f :: SInteger -> SInteger
        f = smtFunctionWithMeasure "leansOnInfinite" (\x -> length (enumFrom x :: SList Integer), [])
          $ \x -> 1 + abs (f (x + 1))

-- | The termination checker looks at each recursive call under the condition that the call is reached. If the same
-- call is used in several places, then SBV represents it only once, and the checker used to consider only the first
-- place it found. Here, the first use of the call is in a branch that can never be taken, so the check passed vacuously,
-- while the second use is taken always.
sharedCall :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
sharedCall using = falseFrom (using cvc5) f >>= horses
  where f :: SInteger -> SInteger
        f = smtFunction "sharedCall"
          $ \x -> let r = f (x + 1)
                  in ite (x .> 0 .&& x .< 0) r (1 + abs r)

-- | SBV names the variables bound by quantifiers itself, as in @l1_s0@. An uninterpreted constant that has
-- the same name used to be captured by the quantifier. So, the claim that every integer equals this constant
-- turned into the claim that every integer equals itself. Instantiating it twice then gives @0 == 1@.
binderCapture :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
binderCapture _ = do
   let c :: SInteger
       c = uninterpret "l1_s0"

   allEqC <- lemma "allEqC"
                   (\(Forall @"x" x) -> x .== c)
                   []

   oops <- lemma "oops"
                 sFalse
                 [proofOf (allEqC `at` Inst @"x" (0 :: SInteger)), proofOf (allEqC `at` Inst @"x" (1 :: SInteger))]

   horses oops

-- | The constant picked by 'some' is named after the name given and its type, as in @c \@Integer@. An uninterpreted
-- constant with that name used to be the very same constant. So we can prove that this constant is 1, by picking
-- it so; and then that it is 2, likewise. Note that the two calls to 'some' are fine on their own: They get different
-- names when they meet in the same proof. It is the uninterpreted constant that ties them together.
someNameClash :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
someNameClash _ = do
   let c :: SInteger
       c = uninterpret "c @Integer"

   cIs1 <- lemma "cIs1" (some "c" (.== (1 :: SInteger)) .== 1 .=> c .== 1) []
   cIs2 <- lemma "cIs2" (some "c" (.== (2 :: SInteger)) .== 2 .=> c .== 2) []

   oops <- lemma "oops" sFalse [proofOf cIs1, proofOf cIs2]

   horses oops

-- | The proof cache used by 'recall' used to fingerprint a proposition without the types of the values in it.
-- So a claim about an uninterpreted integer was confused with the same claim about an uninterpreted 8-bit word
-- of the same name. The square of an integer is at least itself, but this is not true for words, as the
-- multiplication can overflow: Consider 16. This one does not go all the way to the false theorem, the
-- false claim about words coming out as proven is bad enough.
cacheKindClash :: (SMTConfig -> SMTConfig) -> TP (Proof SBool)
cacheKindClash _ = do
   let cI :: SInteger
       cI = uninterpret "c"

       cW :: SWord8
       cW = uninterpret "c"

   _ <- lemma "squareInteger" (cI * cI .>= cI) []

   recall $ lemma "squareWord" (cW * cW .>= cW) []

-- | A proof, smuggled out in an exception.
newtype Leak = Leak (Proof SBool)

instance Show Leak where
  show _ = "Leak"

instance Exception Leak

-- | TP runs a proof script twice: First a dry run, in which nothing is proven and every proof step succeeds, to
-- figure out the layout of the output; and then the real run. The proofs produced by the dry run used to be
-- indistinguishable from the real ones. So we get a proof of falsehood in the dry run, and escape with it
-- in an exception before the real run starts.
dryRunException :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
dryRunException using = do
   res <- liftIO $ try $ runTPWith (using z3) $ lemma "oops" sFalse [] >>= liftIO . throwIO . Leak

   case res of
     Left (Leak oops) -> horses oops
     Right ()         -> error "dryRunException: The proof did not leak."

-- | Similar to 'dryRunException', except we stash the proof from the dry run in a reference, and the real run
-- returns it without proving anything.
dryRunIORef :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
dryRunIORef using = do
   oops <- liftIO $ do ref <- newIORef Nothing
                       runTPWith (using z3) $ do
                          mb <- liftIO $ readIORef ref
                          case mb of
                            Just p  -> pure p
                            Nothing -> do p <- lemma "oops" sFalse []
                                          liftIO $ writeIORef ref (Just p)
                                          pure p
   horses oops

-- | The step is trivial for a non-empty list. Assuming its intros in the base case
-- used to let us prove that even the empty list is non-empty.
inductBase :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
inductBase _ = induct "nonEmpty" (\(Forall xs) -> sNot (null xs)) $
               \_ _ -> [sFalse] |- sTrue =: qed

-- | Even satisfiable intros can hide a counterexample when they restrict an extra argument.
inductBaseArg :: (SMTConfig -> SMTConfig) -> TP (Proof (Forall "xs" [Integer] -> Forall "a" Integer -> SBool))
inductBaseArg _ = induct "emptyImpliesPositive" (\(Forall xs) (Forall a) -> null xs .=> a .> 0) $
                  \_ _ a -> [a .> 0] |- sTrue =: qed

-- | The two lists agree when both are empty or both are non-empty. The base
-- case must also check the two ways in which just one list can be empty.
inductBasePair :: (SMTConfig -> SMTConfig) -> TP (Proof ((Forall "xs" [Integer], Forall "ys" [Integer]) -> SBool))
inductBasePair _ = induct "emptyTogether" (\(Forall xs, Forall ys) -> null xs .== null ys) $
                   \_ _ -> [sFalse] |- sTrue =: qed

-- | The negated base case is inconsistent here. It must be popped before checking the step.
inductBaseScope :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
inductBaseScope _ = induct "alwaysEmpty" (\(Forall xs) -> null xs) $
                    \_ _ -> [] |- sTrue =: sFalse =: qed

-- | The induction hypothesis is handed to the user as a proof, to be used in the inductive step. It used to be usable
-- anywhere, if it could be taken out of the step. So we claim falsehood for all lists, which makes the induction
-- hypothesis a proof of falsehood; and escape with it in an exception.
hypothesisLeak :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
hypothesisLeak using = do
   res <- liftIO $ try $ runTPWith (using z3)
                       $ induct "bogus"
                                (\(Forall @"xs" (_ :: SList Integer)) -> sFalse) $
                                \ih (_, _) -> [] |- (throw (Leak ih) :: SBool)
                                                 =: sTrue
                                                 =: qed

   case res of
     Left (Leak oops) -> horses oops
     Right _          -> error "hypothesisLeak: The induction hypothesis did not leak."

-- | Instantiation produces a 'Proof Bool', even when the hypothesis ignores
-- both arguments and the resulting proposition is simply false.
newtype LeakAt = LeakAt (Proof Bool) deriving Show

instance Exception LeakAt

-- | Like 'hypothesisLeak', but instantiate the hypothesis before it escapes.
hypothesisAtLeak :: IO ()
hypothesisAtLeak = do
   let cfg = tpQuiet True z3
   res <- try $ runTPWith cfg
              $ induct "bogus"
                       (\(Forall @"xs" (_ :: SList Integer)) (Forall @"a" (_ :: SInteger)) -> sFalse) $
                       \ih _ a -> [] |- (throw (LeakAt (ih `at` Inst @"a" a)) :: SBool)
                                     =: sTrue
                                     =: qed

   case res of
     Left (LeakAt oops) -> do
       result <- try $ runTPWith cfg $ horses oops
       case result of
         Left (ErrorCall msg) -> "An induction hypothesis is used outside of its induction" `isInfixOf` msg @? msg
         Right p              -> error $ "Escaped induction hypothesis accepted: " ++ show p
     Right _            -> error "hypothesisAtLeak: The induction hypothesis did not leak."

-- | A leaked induction hypothesis cannot be used, as 'hypothesisLeak' shows. But it used to be displayed as
-- @[Proven]@, with nothing to trust: Here, as a proof of falsehood.
hypothesisDisplay :: (SMTConfig -> SMTConfig) -> TP (Proof SBool)
hypothesisDisplay using = do
   res <- liftIO $ try $ runTPWith (using z3)
                       $ induct "bogus"
                                (\(Forall @"xs" (_ :: SList Integer)) -> sFalse) $
                                \ih (_, _) -> [] |- (throw (Leak ih) :: SBool)
                                                 =: sTrue
                                                 =: qed

   case res of
     Left (Leak oops) -> pure oops
     Right _          -> error "hypothesisDisplay: The induction hypothesis did not leak."

-- | Similar to 'hypothesisLeak', but without throwing anything: A measure helper is a proof script that SBV runs
-- on its own, when it checks the termination of a function. So we define a function in the inductive step, with a
-- measure helper that uses the induction hypothesis to prove falsehood, and stashes that proof in a reference. The
-- bogus induction itself fails, but by then the helper has already run.
hypothesisInMeasure :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
hypothesisInMeasure using = do
   ref <- liftIO $ newIORef Nothing

   let stash ih = do p <- lemma "oops" sFalse [proofOf ih]
                     liftIO $ writeIORef ref (Just p)
                     pure p

       f :: Proof SBool -> SInteger -> SInteger
       f ih = smtFunctionWithMeasure "hypothesisInMeasure" (abs, [measureLemma (stash ih)])
            $ \x -> ite (x .== 0) 0 (f ih (abs x - 1))

   res <- liftIO $ try $ runTPWith (using z3)
                       $ induct "bogus"
                                (\(Forall @"xs" (_ :: SList Integer)) -> sFalse) $
                                \ih (_, xs) -> [] |- f ih (length xs) .>= 0
                                                  =: sTrue
                                                  =: qed

   mb <- liftIO $ readIORef ref

   case (mb, res) of
     (Just oops, _)                         -> horses oops
     (Nothing,   Left (e :: SomeException)) -> error $ "hypothesisInMeasure: No proof was stashed:\n" ++ show e
     (Nothing,   Right _)                   -> error "hypothesisInMeasure: No proof was stashed, and the induction went through."

-- | A function that is marked productive, but is not: The recursive call is an argument to append, not to cons, and
-- append was taken to be a constructor. So this was reported as a function with an infinite result, which is misleading:
-- It should be rejected outright, just like any other function that is not guarded.
appendNotGuarded :: (SMTConfig -> SMTConfig) -> TP (Proof (Forall "n" Integer -> SBool))
appendNotGuarded _ = lemma "negativeLength" (\(Forall n) -> length (grow n) .< 0) []
  where grow :: SInteger -> SList Integer
        grow = smtProductiveFunction "growTP" $ \n -> grow n L.++ [1]

-- | Bound variables need the same domain restriction as free variables.
rationalGoal :: Exists "q" Rational -> SBool
rationalGoal (Exists q) = q .== 1 .&& q .== 2

quantifiedRational :: (SMTConfig -> SMTConfig) -> TP (Proof (Exists "q" Rational -> SBool))
quantifiedRational _ = lemma "oneIsTwo" rationalGoal []

-- | No character can form a singleton string of length two.
quantifiedChar :: (SMTConfig -> SMTConfig) -> TP (Proof (Exists "c" Char -> SBool))
quantifiedChar _ = lemma "twoChars" (\(Exists c) -> length (L.singleton c) .== 2) []

-- | Same, when the rational is inside another value.
quantifiedNested :: (SMTConfig -> SMTConfig) -> TP (Proof (Exists "t" (Rational, Integer) -> SBool))
quantifiedNested _ = lemma "nested" (\(Exists t) -> (t^._1) .== 1 .&& (t^._1) .== 2) []

-- | Converting a real to a rational used to assume that the real is rational, without leaving any trace of this
-- assumption. So, an arbitrary real was proven to be rational. The conversion is now a function that is only
-- specified over the rationals, and this must fail. (The solver cannot decide this, hence the time limit.)
rationalAssumed :: (SMTConfig -> SMTConfig) -> TP (Proof SBool)
rationalAssumed using = lemmaWith (using z3{solverSetOptions = [SetTimeOut 2000]}) "cIsRational" (sRationalToSReal (sRealToSRational c) .== c) []
  where c :: SReal
        c = uninterpret "c"

-- | An axiom is accepted as is, so one can prove anything with a bad one. That is by design, but the result
-- used to be shown as @[Proven]@, with nothing to tell that it rests on something we did not check.
axiomDirect :: (SMTConfig -> SMTConfig) -> TP (Proof SBool)
axiomDirect _ = do
   bad <- axiom "bad" (\(Forall @"x" (x :: SInteger)) -> x .== x + 1)
   lemma "oneIsTwo" ((1 :: SInteger) .== 2) [proofOf bad]

-- | Same, where the axioms are used by lemmas that the final result depends on.
axiomIndirect :: (SMTConfig -> SMTConfig) -> TP (Proof SBool)
axiomIndirect _ = do
   bad1 <- axiom "bad1" (\(Forall @"x" (x :: SInteger)) -> x .== x + 1)
   bad2 <- axiom "bad2" (\(Forall @"x" (x :: SInteger)) -> x .== x + 2)

   oneIsTwo   <- lemma "oneIsTwo"   ((1 :: SInteger) .== 2) [proofOf bad1]
   oneIsThree <- lemma "oneIsThree" ((1 :: SInteger) .== 3) [proofOf bad2]

   lemma "twoIsThree" ((2 :: SInteger) .== 3) [proofOf oneIsTwo, proofOf oneIsThree]

-- | The termination checker used to look for recursive calls only in the body of the function itself. A call made
-- from inside an array defined by a lambda is in a separate piece of the definition, which was not inspected. So the
-- function was taken to be non-recursive, and its inconsistent defining equation was accepted with no checks.
hiddenInArray :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
hiddenInArray _ = bothWays (hidden 0 .== 5) >>= horses
  where hidden :: SInteger -> SInteger
        hidden = smtFunction "hiddenInArray"
               $ \x -> 1 + readArray (lambdaArray hidden :: SArray Integer Integer) x

-- | Same, with an explicit measure. Since no recursive call was seen, the measure was not even looked at.
hiddenInArrayMsr :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
hiddenInArrayMsr _ = bothWays (hidden 0 .== 5) >>= horses
  where hidden :: SInteger -> SInteger
        hidden = smtFunctionWithMeasure "hiddenInArrayMsr" (abs, [])
               $ \x -> 1 + readArray (lambdaArray hidden :: SArray Integer Integer) x

-- | Same, where the array refers to a helper that calls the function back. The helper has a visible call to the
-- function, but the function has no visible call to the helper: The cycle must still be noticed.
hiddenViaHelper :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
hiddenViaHelper _ = bothWays (hidden 0 .== 5) >>= horses
  where hidden, helper :: SInteger -> SInteger
        hidden = smtFunction "hiddenViaHelper"
               $ \x -> 1 + readArray (lambdaArray helper :: SArray Integer Integer) x
        helper = smtFunction "hiddenHelper" hidden

-- | Same, where the recursive call is inside a quantified formula. Here the function says that it is true exactly
-- when it is false everywhere.
hiddenInQuantifier :: (SMTConfig -> SMTConfig) -> TP (Proof Horses)
hiddenInQuantifier _ = bothWays (liar 0) >>= horses
  where liar :: SInteger -> SBool
        liar = smtFunction "liar" $ \_ -> quantifiedBool (\(Forall y) -> sNot (liar y))

-- | If the solver was given an inconsistent definition, then anything follows from any statement about the function
-- so defined. We derive an absurdity from a condition, and from its negation.
bothWays :: SBool -> TP (Proof Falsehood)
bothWays cond = do
   yes <- lemma "yes" (\(Forall @"b" (b :: SInteger)) ->      cond .=> b .== b + 1) []
   no  <- lemma "no"  (\(Forall @"b" (b :: SInteger)) -> sNot cond .=> b .== b + 1) []

   lemma "false" (\(Forall @"b" (_ :: SInteger)) -> sFalse) [proofOf yes, proofOf no]
