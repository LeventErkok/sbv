-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.NameCapture
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- User given names that end up standing for something other than what the user meant:
-- Names that coincide with the names SBV generates for bound variables, which would be
-- captured by the binder; and names that are used for two different things. Unless noted
-- otherwise, each test here used to prove a false statement, and must be rejected.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.NameCapture(tests) where

import Utils.SBVTestFramework

import Prelude hiding (map)
import Data.List (isInfixOf)
import Data.SBV.Control (CheckSatResult(Sat), checkSat, query)
import Data.SBV.Internals (SBVRunMode(LambdaGen), constraintStr, mkNewState)
import Data.SBV.List (map)
import qualified Data.SBV.List as L

import Control.Exception (evaluate, try, SomeException)

-- | Run a proof, the gold file should show it being rejected.
capture :: Provable a => TestName -> a -> TestTree
capture nm p = goldenString nm $ do
   res <- try (proveWith z3 p)
   pure $ case res of
            Left (e :: SomeException) -> "REJECTED:\n" ++ show e ++ "\n"
            Right r                   -> "RESULT: "    ++ show r ++ "\n"

-- | An uninterpreted constant with the given name
c :: String -> SInteger
c = uninterpret

-- Test suite
tests :: TestTree
tests = testGroup "Basics.NameCapture"
   [ commentNames
     -- Every integer equals the constant: The constant has the name of the quantified variable.
   , capture "nameCapture_quantifier"     $ quantifiedBool (\(Forall @"x" x) -> x .== c "l1_s0")

     -- Same, the name coming with its own bars
   , capture "nameCapture_quantifierBars" $ quantifiedBool (\(Forall @"x" x) -> x .== c "|l1_s0|")

     -- Nested quantifiers: The constant has the name of the inner variable
   , capture "nameCapture_nested"         $ quantifiedBool (\(Forall @"x" (x :: SInteger)) (Forall @"y" y) -> x .== x .&& y .== c "l2_s0")

     -- A function that adds a constant to its argument doubles it: The constant has the name of the parameter.
   , capture "nameCapture_function"       $ let f :: SInteger -> SInteger
                                                f = smtFunction "nameCaptureF" (\x -> x + c "l1_s0")
                                            in \x -> f x .== 2 * x

     -- Same, in a lambda
   , capture "nameCapture_lambda"         $ \(xs :: SList Integer) -> map (+ c "l1_s0") xs .== map (\(x :: SInteger) -> 2 * x) xs

     -- Keep the right operand reachable so SBV must check the reserved names.
   , capture "nameCapture_args"           $ \(x :: SInteger) -> x .== 0 .|| c "args0" .== 0
   , capture "nameCapture_top"            $ \(x :: SInteger) -> x .== 0 .|| c "s0"    .== 0

     -- The constant picked by some is named after the name given and its type. An uninterpreted constant
     -- with that name is the very same constant; so we can claim a property of it, while it should be arbitrary.
   , capture "nameCapture_some"           $ some "c" (.== (1 :: SInteger)) .== 1 .=> c "c @Integer" .== 1
   , capture "nameCapture_someFlipped"    $ c "c @Integer" .== 1 .|| some "c" (.== (1 :: SInteger)) ./= 1

     -- Similarly, a defined function is named after its name and type. An uninterpreted function with that
     -- name is the very same function; so we can claim a property of it, while it should be arbitrary.
   , capture "nameCapture_defined"        $ \x -> one x .== 1 .=> oneAlias x .== 1
   , capture "nameCapture_definedFlipped" $ \x -> oneAlias x .== 1 .|| one x ./= 1

     -- Special relations are identified by the name given. Two different relations with the same name
     -- used to stand for the first one: The transitive closures of less-than and of the empty relation were equal.
   , capture "nameCapture_closure"        $ \x y -> mkTransitiveClosure "tc" lt (x, y) .== mkTransitiveClosure "tc" none (x, y)

     -- Similarly: Less-than-or-equal is a partial order, less-than is not.
   , capture "nameCapture_order"          $ isPartialOrder "po" leq .== isPartialOrder "po" lt

     -- Using the same relation with the same name several times is fine. These must remain provable.
   , capture "nameCapture_closureSame"    $ \x y -> mkTransitiveClosure "tc" lt (x, y) .== mkTransitiveClosure "tc" lt (x, y)
   , capture "nameCapture_orderSame"      $ isPartialOrder "po" leq .== isPartialOrder "po" leq

     -- Names reach the solver as symbols. A name that closes its own quotes can smuggle in arbitrary commands: Below, we
     -- declare the constant, assert false, check for satisfiability, and stop the solver. SBV used to read the answer to
     -- that check as the answer to its own, and thus "prove" that an integer equals its successor.
   , capture "nameCapture_inject"         $ let f = c ("f| () Int)" ++ padding ++ payload) in f .== f + 1

     -- Same, with a name that has the form of the ones SBV uses internally. These were not quoted at all.
   , capture "nameCapture_injectInternal" $ let f = c ("sbv.internal.f () Int)" ++ padding ++ payload) in f .== f + 1

     -- Same, with a function that has a definition
   , capture "nameCapture_injectDefined"  $ let f :: SInteger -> SInteger
                                                f = smtFunction ("f| ((x Int)) Int x)" ++ padding ++ payload) (+ 1)
                                            in \x -> f x .== x

     -- Other characters that have no place in a name
   , capture "nameCapture_backslash"      $ c "f\\" .== c "f\\" + 1
   , capture "nameCapture_newline"        $ c "f\n(assert false)" .== c "f\n(assert false)" + 1

     -- The other places that take a name
   , capture "nameCapture_injectSome"     $ some "c|) (assert false) (push 0 ; " (.== (1 :: SInteger)) .== 2
   , capture "nameCapture_injectClosure"  $ \x y -> mkTransitiveClosure "tc|) (assert false) (push 0 ; " lt (x, y) .== sNot (mkTransitiveClosure "tc|) (assert false) (push 0 ; " lt (x, y))
   , capture "nameCapture_injectOrder"    $ isPartialOrder "po|) (assert false) (push 0 ; " leq .== sNot (isPartialOrder "po|) (assert false) (push 0 ; " leq)

     -- Names starting with "sbv." are for the functions and values SBV itself defines. A user given name of that form could
     -- stand for one of those, or hide from the models. So, they are rejected wherever a name is taken.
   , capture "nameCapture_sbvFree"        $ c "sbv.x" .== c "sbv.x"
   , capture "nameCapture_sbvFreeBars"    $ c "|sbv.x|" .== c "|sbv.x|"
   , capture "nameCapture_sbvHidden"      $ c "sbv.internal.s0" .== c "sbv.internal.s0"
   , capture "nameCapture_sbvDefined"     $ let f :: SList Integer -> SList Integer
                                                f = smtFunction "sbv.reverse" id
                                            in \xs -> f xs .== xs
   , capture "nameCapture_sbvSome"        $ some "sbv.minimum" (.== (1 :: SInteger)) .== 1
   , capture "nameCapture_sbvClosure"     $ \x y -> mkTransitiveClosure "sbv.tc" lt (x, y) .== mkTransitiveClosure "sbv.tc" lt (x, y)
   , capture "nameCapture_sbvOrder"       $ isPartialOrder "sbv.po" leq .== isPartialOrder "sbv.po" leq
   , capture "nameCapture_sbvLabel"         (namedConstraint "sbv.label" sTrue >> pure sTrue :: Symbolic SBool)

     -- The functions SBV defines are not affected. This must remain provable.
   , capture "nameCapture_sbvOwn"         $ \(xs :: SList Integer) -> xs .== literal [1, 2, 3] .=> L.reverse xs .== literal [3, 2, 1]

     -- Names that need quotes are fine, so long as they stay in them. These must remain provable.
   , capture "nameCapture_quoted"         $ c "a name; with (parens) and \"quotes\"" .== c "a name; with (parens) and \"quotes\""
   ]
  where padding = concat (replicate 3 "(set-info :a 1)")
        payload = "(assert false)(check-sat)(exit) ;"

        lt, leq, none :: Relation Integer
        lt   (a, b) = a .<  b
        leq  (a, b) = a .<= b
        none _      = sFalse

        one, oneAlias :: SInteger -> SInteger
        one      = smtFunction "nameCaptureOne" (const 1)
        oneAlias = uninterpret "nameCaptureOne @(SBV Integer -> SBV Integer)"

-- Text in a comment must not introduce another SMT command. Model lookup
-- should still use the original observation and objective names.
commentNames :: TestTree
commentNames = testGroup "commentNames"
  [ testCase "label" $
      falsifiable $ \(x :: SInteger) -> label badName (x .== x + 1)
  , testCase "label in smtFunction" $ falsifiable f
  , testCase "label in quantifier" $
      falsifiable $ quantifiedBool $ \(Forall (y :: SInteger)) -> label badName (y .== y + 1)
  , testCase "label in list lambda" $
      falsifiable $ \(xs :: SList Integer) -> L.all (\v -> label badName (v .== v + 1)) xs
  , testCase "label in lambdaArray" $
      falsifiable $ \(i :: SInteger) -> readArray (lambdaArray (\x -> label badName (x .== x + 1))) i
  , testCase "observe" $
      falsifiable $ \(x :: SInteger) -> observe badName x .== x + 1
  , testCase "function name" $
      rejectName $ prove (smtFunction badName (\(x :: SInteger) -> x .== 0))
  , testCase "mutually recursive function name" $
      let evenF, oddF :: SInteger -> SBool
          evenF = smtFunction "evenF" $ \x -> ite (x .<= 0) sTrue  (oddF  (x-1))
          oddF  = smtFunction badName $ \x -> ite (x .<= 0) sFalse (evenF (x-1))
      in rejectName $ prove evenF
  , testCase "axiom dependency name" $ rejectName $ do
      st <- mkNewState defaultSMTCfg (LambdaGen (Just 0))
      smt <- constraintStr st $ \(Forall y) -> y .== c "g\r(assert false)"
      evaluate (length smt)
  , testCase "observation lookup" $ do
      r <- sat $ \(x :: SInteger) -> observe badName x .== 3
      getModelValue badName r == Just (3 :: Integer) @? show r
  , testCase "objective" $ do
      let goal = "g\n(assert (= s0 100))"
      LexicographicResult r <- optimize Lexicographic $ do
        x <- sInteger "x"
        constrain $ x .>= 3
        minimize goal x
      getModelValue "x" r == Just (3 :: Integer) @? show (SatResult r)
      case getModelObjectiveValue goal r of
        Just (RegularCV v) -> fromCV v == (3 :: Integer) @? show v
        _                  -> assertFailure (show (SatResult r))
  , testCase "incremental label" $ do
      r <- runSMT $ do x <- sInteger "x"
                       query $ do constrain $ label badName (x .== 3)
                                  checkSat
      r == Sat @? show r
  , testCase "generated SMT" $ do
      smt <- generateSMTBenchmarkSat $ \(x :: SInteger) -> label "a\rb\nc\r\nd\NULe" (x .== 3)
      " ; a b c  d e" `isInfixOf` smt @? smt
  ]
  where badName = "L\n(assert false)"

        rejectName :: IO a -> Assertion
        rejectName = expectSBVError ["cannot be used", "control characters"]

        falsifiable :: Provable a => a -> Assertion
        falsifiable p = do r <- prove p
                           case r of
                             ThmResult Satisfiable{} -> pure ()
                             _                       -> assertFailure (show r)

        -- End f7 with true and move its actual result into a second definition.
        f :: SInteger -> SBool
        f = smtFunction "f7" $ \x -> label injected (x .== x + 1)
        injected = "L\ntrue)))))\n(define-fun junk ((l1_s0 Int)) Bool (let ((l1_s1 1)) "
                ++ "(let ((l1_s2 (+ l1_s0 l1_s1))) (let ((l1_s3 (= l1_s0 l1_s2))) (let ((l1_s4 l1_s3))"
