-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.ADT.Registration
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Registration of ADT dependencies without incidental uses of their fields.
-----------------------------------------------------------------------------

{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.ADT.Registration (tests) where

import Data.Proxy (Proxy(..))
import Control.DeepSeq (force)
import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad (void)
import Data.List (isInfixOf)
import Data.SBV.Control
import qualified Data.SBV.Dynamic as D
import qualified Documentation.SBV.Examples.Puzzles.Fish as Fish
import qualified Documentation.SBV.Examples.Puzzles.Garden as Garden
import qualified Documentation.SBV.Examples.Uninterpreted.Sort as Sort
import Test.Tasty.HUnit (assertEqual)
import Utils.SBVTestFramework

-- | A parameterized leaf whose definition must be discovered from its uses.
newtype RegistrationLeaf a = RegistrationLeaf a deriving (Eq, Ord, Show)

-- | An ADT reference underneath a tuple field.
newtype RegistrationTuple = RegistrationTuple (RegistrationLeaf Word8, Word8) deriving Show

-- | An ADT reference underneath a list field.
newtype RegistrationList = RegistrationList [RegistrationLeaf Word8] deriving Show

-- | An ADT reference underneath a set field.
newtype RegistrationSet = RegistrationSet (RCSet (RegistrationLeaf Word8)) deriving Show

-- | An ADT reference in an array's index type.
newtype RegistrationKey = RegistrationKey (ArrayModel (RegistrationLeaf Word8) Word8) deriving Show

-- | An ADT reference in an array's element type.
newtype RegistrationValue = RegistrationValue (ArrayModel Word8 (RegistrationLeaf Word8)) deriving Show

-- | A synonym must not hide dependencies from the registration traversal.
type RegistrationAlias = ([RegistrationLeaf Word8], Word8)

-- | A field whose container structure is supplied by a type synonym.
newtype RegistrationSynonym = RegistrationSynonym RegistrationAlias deriving Show

-- | Type arguments may themselves contain ADT references behind containers.
newtype RegistrationParameter a = RegistrationParameter (Maybe ([RegistrationLeaf a], a)) deriving Show

-- | Discover dependencies of an ADT that is itself only referenced by name.
newtype RegistrationChain = RegistrationChain RegistrationTuple deriving Show

-- | The root of a mutually recursive group, with a nested reference to its peer.
data RegistrationEven = RegistrationEnd | RegistrationEven (RegistrationOdd, Word8) deriving Show

-- | The return edge of the mutually recursive group.
newtype RegistrationOdd = RegistrationOdd RegistrationEven deriving Show

-- | Recursion through a type argument must not make retained metadata cyclic.
data RegistrationParamCycle = RegistrationParamEnd
                            | RegistrationParamNext (RegistrationParamLink RegistrationParamCycle)
                            deriving Show

-- | A parameter carrying the return edge of a recursive dependency.
newtype RegistrationParamLink a = RegistrationParamLink a deriving Show

-- Both fields refer to a sort called Color, with different constructors.
data RegistrationPalette = RegistrationPalette Garden.Color Fish.Color

-- An independent uninterpreted sort, also named Q.
data Q

data RegistrationPair = RegistrationPair Q Sort.Q

-- Same constructor names as Garden.Color, for the literal cache.
data Color = Red | Yellow | Blue

mkSymbolic [''RegistrationPalette, ''Q, ''RegistrationPair, ''Color]

-- The recursion belongs to the outer type. Maybe and Either are independent
-- declarations even when first registered with the outer type as an argument.
data RegistrationMaybe  = RegistrationMaybe  Integer (Maybe RegistrationMaybe)       deriving Show
data RegistrationEither = RegistrationEither Integer (Either Bool RegistrationEither) deriving Show

mkSymbolic [''RegistrationMaybe, ''RegistrationEither]

-- | Generate all schemas without registering any symbolic values in advance.
mkSymbolic [''RegistrationLeaf, ''RegistrationTuple, ''RegistrationList, ''RegistrationSet, ''RegistrationKey, ''RegistrationValue, ''RegistrationSynonym, ''RegistrationParameter, ''RegistrationChain, ''RegistrationEven, ''RegistrationOdd, ''RegistrationParamCycle, ''RegistrationParamLink]

-- | Each fresh solver session uses only its root type, through either a literal
-- or a fresh variable. Field selectors and extra inner-type inputs must not mask
-- missing schemas.
tests :: TestTree
tests = testGroup "ADT.Registration" $
  [ sortClashes
  , testGroup "modelType"
      [ testCase "qualified enum lookup" $ do
          r <- gardenRed
          case getModelValue "color" r of
            Just Garden.Red -> pure ()
            _               -> assertFailure (show r)
          case getModelValue "color" r :: Maybe Color of
            Nothing -> pure ()
            Just _  -> assertFailure "Accepted a different Color type"
      , testCase "qualified enum inside a list" $ do
          r <- sat $ do cs <- sList "colors"
                        pure $ cs .== literal [Garden.Red]
          case getModelValue "colors" r of
            Just [Garden.Red] -> pure ()
            _                 -> assertFailure (show r)
          case getModelValue "colors" r :: Maybe [Color] of
            Nothing -> pure ()
            Just _  -> assertFailure "Accepted a different Color type"
      , testCase "qualified enum extraction" $ do
          r <- gardenRed
          case extractModel r of
            Just Garden.Red -> pure ()
            _               -> assertFailure (show r)
          case extractModel r :: Maybe Color of
            Nothing -> pure ()
            Just _  -> assertFailure "Accepted a different Color type"
      ]
  , testCase "literal-only symbolic constraint" $ do
      result <- runSMT $ do
        constrain (uninterpret "observeRegistrationEnd" (literal RegistrationEnd) :: SBool)
        query checkSat
      assertEqual "A leaf literal must register its unused recursive partner" Sat result
  , testCase "literal-only query constraint" $ do
      result <- runSMT $ query $ do
        constrain (uninterpret "observeRegistrationEnd" (literal RegistrationEnd) :: SBool)
        checkSat
      assertEqual "A query literal must register its unused recursive partner" Sat result
  , testCase "finite parameter-mediated recursive metadata" $ do
      let leaf = literal RegistrationParamEnd
      void $ evaluate (force (kindOf leaf))
      result <- runSMT $ do
        constrain (uninterpret "observeRegistrationParamEnd" leaf :: SBool)
        query checkSat
      assertEqual "Recursive type arguments must retain a finite declaration registry" Sat result
  ] ++ [ testGroup phase
           [ check interactive "tuple"         (Proxy @RegistrationTuple)
           , check interactive "list"          (Proxy @RegistrationList)
           , check interactive "set"           (Proxy @RegistrationSet)
           , check interactive "array key"     (Proxy @RegistrationKey)
           , check interactive "array value"   (Proxy @RegistrationValue)
           , check interactive "type synonym"  (Proxy @RegistrationSynonym)
           , check interactive "parameter"     (Proxy @(RegistrationParameter Word8))
           , check interactive "transitive"    (Proxy @RegistrationChain)
           , check interactive "mutual root"   (Proxy @RegistrationEven)
           , check interactive "mutual peer"   (Proxy @RegistrationOdd)
           , check interactive "Maybe self"    (Proxy @RegistrationMaybe)
           , check interactive "Either self"   (Proxy @RegistrationEither)
           ]
       | (phase, interactive) <- [("symbolic", Nothing), ("query named", Just False), ("query unnamed", Just True)]
       ]
 where gardenRed = sat $ do c <- free "color"
                            pure $ c .== literal Garden.Red

       check :: forall a. SymVal a => Maybe Bool -> String -> Proxy a -> TestTree
       check interactive testName _ = testCase testName $ do
         result <- runSMT $ case interactive of
           Just anonymous -> query $ do left  <- if anonymous then freshVar_ @a else freshVar @a "left"
                                        right <- if anonymous then freshVar_ @a else freshVar @a "right"
                                        constrain (left ./= right)
                                        checkSat
           Nothing -> do left  <- free "left"  :: Symbolic (SBV a)
                         right <- free "right" :: Symbolic (SBV a)
                         constrain (left ./= right)
                         query checkSat
         assertEqual "Distinct root values must be satisfiable without explicit subfield registration" Sat result

-- Garden's colors form a strict subset of Fish's. Declaring Garden.Color
-- first used to prove that no house could be green or white.
sortClashes :: TestTree
sortClashes = testGroup "sortClashes"
  [ testCase "smaller sort first" $ reject "Color" $ prove $ \(a :: SBV Garden.Color) b ->
      a .== a .&& gardenColors b
  , testCase "larger sort first" $ reject "Color" $ prove $ \b (a :: SBV Garden.Color) ->
      a .== a .&& gardenColors b
  , testCase "both fields in one declaration" $ reject "Color" $ runSMT $
      registerType (Proxy @RegistrationPalette)
  , testCase "distinct empty sorts in one declaration" $ reject "Q" $ runSMT $
      registerType (Proxy @RegistrationPair)
  , testCase "late query variable" $ reject "Color" $ runSMT $ do
      registerType (Proxy @Garden.Color)
      query $ void (freshVar_ @Fish.Color)
  , testCase "uninterpreted sorts can have different cardinalities" $ reject "Q" $ sat $ do
      constrain $ \(Forall (x :: SQ)) (Forall y) -> x .== y
      a <- free_ :: Symbolic Sort.SQ
      b <- free_
      pure (a ./= b)
  , testCase "same symbol at two empty sorts" $ reject "Q" $ prove $
      let p = uninterpret "onQ" :: SQ -> SBool
          q = uninterpret "onQ" :: Sort.SQ -> SBool
      in p (uninterpret "qValue") .== q (uninterpret "qValue")
  , testCase "identical literals under a list" $ reject "Color" $ runSMT $ do
      void $ output (literal [Garden.Red])
      void $ output (literal [Red])
  , testCase "same constructor with different field types" $ reject "Box" $ runSMT $ do
      let box k = KADT "Box" [] [("Box", [k])]
      void $ D.svNewVar_ (box KBool)
      void $ D.svNewVar_ (box KUnbounded)
  , testCase "larger sort alone has a counterexample" $ do
      result <- prove gardenColors
      case result of
        ThmResult Satisfiable{} -> pure ()
        _                       -> assertFailure (show result)
  , testCase "different arguments of the same type" $ do
      result <- runSMT $ do
        registerType (Proxy @(RegistrationLeaf Word8))
        query $ do registerType (Proxy @(RegistrationLeaf Bool))
                   checkSat
      assertEqual "one parametric declaration" Sat result
  , testCase "the same declaration as a dependency and as a root" $ do
      result <- runSMT $ do
        registerType (Proxy @RegistrationEven)
        registerType (Proxy @RegistrationOdd)
        query checkSat
      assertEqual "one mutually recursive group" Sat result
  , testCase "reusing a symbol and literal of the same type" $ do
      result <- runSMT $ do
        constrain $ uninterpret "colors" .== literal [Garden.Red]
        constrain $ uninterpret "colors" .== literal [Garden.Red]
        query checkSat
      assertEqual "repeated declarations agree" Sat result
  ]
  where reject :: Show a => String -> IO a -> Assertion
        reject sortName action = do
          result <- try action
          case result of
            Left (e :: ErrorCall) -> all (`isInfixOf` show e) expected @? show e
            Right r               -> assertFailure $ "Expected a sort conflict, got " ++ show r
          where expected = ["SMT sort " ++ show sortName, "conflicting definitions"]
                        ++ [src | sortName == "Q", src <- ["Registration.Q", "Sort.Q"]]

        gardenColors :: SBV Fish.Color -> SBool
        gardenColors b = b .== literal Fish.Red .|| b .== literal Fish.Yellow .|| b .== literal Fish.Blue
