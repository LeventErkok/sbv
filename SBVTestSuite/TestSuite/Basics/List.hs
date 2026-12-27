-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.List
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test the sequence/list functions.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE OverloadedLists     #-}
{-# LANGUAGE QuasiQuotes         #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.List(tests)  where

import Data.SBV.Control
import Utils.SBVTestFramework

import qualified Control.Exception as C

import           Prelude hiding ((++), (!!))
import qualified Prelude as P   ((++))

import Data.SBV.List ((!!), (++))
import qualified Data.SBV.List as L

import Control.Monad (unless)
import Data.Maybe (catMaybes)
import Data.List (sort, isInfixOf)

-- Test suite
tests :: TestTree
tests =
  testGroup "Basics.List" [
      goldenCapturedIO "seqConcat"     $ \rf -> checkWith z3{redirectVerbose=Just rf} seqConcatSat    Sat
    , goldenCapturedIO "seqConcatBad"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqConcatUnsat  Unsat
    , goldenCapturedIO "seqIndexOf"    $ \rf -> checkWith z3{redirectVerbose=Just rf} seqIndexOfSat   Sat
    , goldenCapturedIO "seqIndexOfBad" $ \rf -> checkWith z3{redirectVerbose=Just rf} seqIndexOfUnsat Unsat
    , goldenCapturedIO "seqExamples1"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples1    Sat
    , goldenCapturedIO "seqExamples2"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples2    Unsat
    , goldenCapturedIO "seqExamples3"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples3    Sat
    , goldenCapturedIO "seqExamples4"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples4    Sat
    , goldenCapturedIO "seqExamples5"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples5    Sat
    , goldenCapturedIO "seqExamples6"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples6    Unsat
    , goldenCapturedIO "seqExamples7"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples7    Sat
    , goldenCapturedIO "seqExamples8"  $ \rf -> checkWith z3{redirectVerbose=Just rf} seqExamples8    Unsat
    , goldenCapturedIO "listFloat1"    $ run listFloat1
    , goldenCapturedIO "listFloat2"    $ run listFloat2
    , goldenCapturedIO "listFloat3"    $ run listFloat3
    , testCase         "seqExamples9"  $ assert seqExamples9
    , testCase "sEnum nested expressions" $ do
        let check actual expected = unliteral (actual :: SList Integer) == Just expected @? show actual
        unliteral ([sEnum|fst (254, True) ..|] :: SList Word8) == Just [254, 255] @? "open range"
        unliteral ([sEnum|251, snd (True, 253) ..|] :: SList Word8) == Just [251, 253, 255] @? "open range with step"
        check [sEnum|fst (1, 0 :: Int) .. 3|] [1, 2, 3]
        check [sEnum|fst (1, 0 :: Int), snd (0 :: Int, 3) .. 7|] [1, 3, 5, 7]
        check [sEnum|literal (sum ([1..2] :: [Integer])) .. 5|] [3, 4, 5]
        check [sEnum|literal (if ",.." == "x" then 1 else 2) .. 3|] [2, 3]
    , testCase "seq.power in a model" $ do
        r <- sat $ do xs <- sList "xs" :: Symbolic (SList Integer)
                      pure $ L.length xs .== 43
        assert $ case getModelValue "xs" r :: Maybe [Integer] of
                   Just xs -> length xs == 43
                   Nothing -> False
    , testCase         "listMinOne"    $ assertIsThm $ \(x :: SInteger)   -> L.minimum (L.singleton x) .== x
    , testCase         "listMaxOne"    $ assertIsThm $ \(x :: SInteger)   -> L.maximum (L.singleton x) .== x
    , testCase         "listMinTwo"    $ assertIsThm $ \(x :: SInteger) y -> L.minimum (L.singleton x ++ L.singleton y) .== x `smin` y
    , testCase         "listMaxTwo"    $ assertIsThm $ \(x :: SInteger) y -> L.maximum (L.singleton x ++ L.singleton y) .== x `smax` y
    , testCase         "listDelFirst"  $ assertIsThm $ \(xs :: SList Integer)    -> xs .== [1, 2, 1] .=> L.delete 1 xs .== [2, 1]
    , testCase         "listDiffFirst" $ assertIsThm $ \(xs :: SList Integer)    -> xs .== [1, 2, 1] .=> xs L.\\ [1] .== [2, 1]
    , testCase         "listDiffDups"  $ assertIsThm $ \(xs :: SList Integer) ys -> xs .== [1, 1, 1, 2] .&& ys .== [1, 1] .=> xs L.\\ ys .== [1, 2]
    , testGroup "floats" [ testCase nm (assertIsThm p) | (nm, p) <- listFloatProps ]
    , testCase "listCharRange1" $ rejected $ prove $ \(s :: SString) -> s .== literal "\x30000" .=> L.length s .== 9
    , testCase "listCharRange2" $ rejected $ prove $ \(c :: SChar)   -> c ./= literal '\x30000'
    , testCase "listCharRange3" $ assertIsThm   $ \(c :: SChar)   -> c .<= literal '\x2FFFF'
    ]
  where rejected :: IO ThmResult -> Assertion
        rejected act = do r <- C.try act
                          case r of
                            Left (C.ErrorCall msg) | "out of range" `isInfixOf` msg -> pure ()
                            Left e                                                  -> C.throwIO e
                            Right res                                               -> error $ "Expected a rejection, got: " P.++ show res

-- | Functions that compare elements must follow Haskell on floats: NaN is not equal to itself, and the two zeros
-- are equal. The solver compares elements of sequences as objects, which differs on both counts.
listFloatProps :: [(String, SDouble -> SDouble -> SBool)]
listFloatProps =
   [ ("listFloatElemNaN",      \x _ -> fpIsNaN x .=> sNot (x `L.elem` one x))
   , ("listFloatNotElemNaN",   \x _ -> fpIsNaN x .=> x `L.notElem` one x)
   , ("listFloatElemZero",     \x y -> zeros x y .=> x `L.elem` one y)
   , ("listFloatElem",         \x y -> sNot (fpIsNaN x) .=> x `L.elem` (one y ++ one x))
   , ("listFloatPrefixNaN",    \x _ -> fpIsNaN x .=> sNot (one x `L.isPrefixOf` one x))
   , ("listFloatPrefixZero",   \x y -> zeros x y .=> one x `L.isPrefixOf` (one y ++ one 1))
   , ("listFloatSuffixNaN",    \x _ -> fpIsNaN x .=> sNot (one x `L.isSuffixOf` one x))
   , ("listFloatSuffixZero",   \x y -> zeros x y .=> one x `L.isSuffixOf` (one 1 ++ one y))
   , ("listFloatInfixNaN",     \x _ -> fpIsNaN x .=> sNot (one x `L.isInfixOf` (one 1 ++ one x ++ one 2)))
   , ("listFloatInfixZero",    \x y -> zeros x y .=> one x `L.isInfixOf` (one 1 ++ one y ++ one 2))
   , ("listFloatIndexNaN",     \x _ -> fpIsNaN x .=> L.indexOf (one x) (one x) .== -1)
   , ("listFloatIndexZero",    \x y -> zeros x y .=> L.indexOf (one 1 ++ one y) (one x) .== 1)
   , ("listFloatOffIdxZero",   \x y -> zeros x y .=> L.offsetIndexOf (one y ++ one y) (one x) 1 .== 1)
   , ("listFloatOffIdxBad",    \x y -> L.offsetIndexOf (one y) (one x) 2 .== -1 .&& L.offsetIndexOf (one y) (one x) (-1) .== -1)
   , ("listFloatOffIdxEmpty",  \x y -> L.offsetIndexOf (one y ++ one x) L.nil 2 .== 2)
   , ("listFloatReplaceNaN",   \x _ -> fpIsNaN x .=> L.length (L.replace (one x) (one x) L.nil) .== 1)
   , ("listFloatReplaceZero",  \x y -> let r = L.replace (one 1 ++ one y) (one x) (one 2 ++ one 3)
                                       in zeros x y .=> L.head r .== 1 .&& L.length r .== 3)
   , ("listFloatReplaceEmpty", \x y -> L.length (L.replace (one y) (L.tail (one x)) (one 2)) .== 2)
   ]
  where one :: SDouble -> SList Double
        one = L.singleton

        zeros x y = fpIsPositiveZero x .&& fpIsNegativeZero y

checkWith :: SMTConfig -> Symbolic () -> CheckSatResult -> IO ()
checkWith cfg props csExpected = runSMTWith cfg{verbose=True} $ do
        _ <- props
        query $ do cs <- checkSat
                   unless (cs == csExpected) $
                     case cs of
                       Unsat  -> error "Failed! Expected Sat, got UNSAT"
                       DSat{} -> error "Failed! Expected Sat, got delta-sat"
                       Sat    -> getModel         >>= \r -> error $ "Failed! Expected Unsat, got SAT:\n" P.++ show (SatResult (Satisfiable cfg r))
                       Unk    -> getUnknownReason >>= \r -> error $ "Failed! Expected Unsat, got UNK:\n" P.++ show r

seqConcatSat :: Symbolic ()
seqConcatSat = constrain $ [sEnum|1..3|] ++ [sEnum|4..6|] .== ([sEnum|1..6|] :: SList Integer)

seqConcatUnsat :: Symbolic ()
seqConcatUnsat = constrain $ [sEnum|1..3|] ++ [sEnum|4..6|] .== ([sEnum|1..7|] :: SList Integer)

seqIndexOfSat :: Symbolic ()
seqIndexOfSat = constrain $ L.indexOf ([1,2,3,1,2,3] :: SList Integer) [1] .== 0

seqIndexOfUnsat :: Symbolic ()
seqIndexOfUnsat = constrain $ L.indexOf ([1,2,3,1,2,3] :: SList Integer) [1] ./= 0

-- Basic sequence operations
seqExamples1 :: Symbolic ()
seqExamples1 = constrain $ sAnd
  [ L.singleton (([1,2,3] :: SList Integer) !! 1) ++ L.singleton (([1,2,3] :: SList Integer) !! 0) .== [2,1]
  , ([1,2,3,1,2,3] :: SList Integer) `L.indexOf` [1]                                               .== 0
  , L.offsetIndexOf ([1,2,3,1,2,3] :: SList Integer) [1] 1                                         .== 3
  , L.subList ([4,4,1,2,3,5,5] :: SList Integer)     2 3                                           .== [1,2,3]
  ]

-- A list cannot overlap with two different elements
seqExamples2 :: Symbolic ()
seqExamples2 = do
  a :: SList Integer <- sList "a"
  constrain $ a ++ [2] .== [1] ++ a

-- Strings a, b, c can have a non-trivial overlap.
seqExamples3 :: Symbolic ()
seqExamples3 = do
  [a, b, c :: SList Integer] <- sLists ["a", "b", "c"]
  constrain $ a ++ b .== [sEnum|1..4|]
  constrain $ b ++ c .== [sEnum|3..6|]
  constrain $ sNot $ b .== []

-- There is a solution to a of length at most 2.
seqExamples4 :: Symbolic ()
seqExamples4 = do
  [a, b :: SList Integer] <- sLists ["a", "b"]
  constrain $ [sEnum|1..3|] ++ a .== b ++ [sEnum|3..5|]
  constrain $ L.length a .<= 2

-- There is a solution to a that is not a sequence of 1's.
seqExamples5 :: Symbolic ()
seqExamples5 = do
  [a, b, c :: SList Integer] <- sLists ["a", "b", "c"]
  constrain $ a ++ [1,2] ++ b .== b ++ [2,1] ++ c
  constrain $ c .== a ++ b
  constrain $ sNot $ a ++ [1] .== [1] ++ a

-- Contains is transitive.
seqExamples6 :: Symbolic ()
seqExamples6 = do
  [a, b, c :: SList Integer] <- sLists ["a", "b", "c"]
  constrain $ b `L.isInfixOf` a
  constrain $ c `L.isInfixOf` b
  constrain $ sNot $ c `L.isInfixOf` a

-- But containment is not a linear order.
seqExamples7 :: Symbolic ()
seqExamples7 = do
  [a, b, c :: SList Integer] <- sLists ["a", "b", "c"]
  constrain $ b `L.isInfixOf` a
  constrain $ c `L.isInfixOf` a
  constrain $ sNot $ c `L.isInfixOf` b
  constrain $ sNot $ b `L.isInfixOf` c
  -- Already implied by non-containment. Z3 5.5.0 needs this to find a model.
  constrain $ b ./= c

-- Any string is equal to the prefix and suffix that add up to its length.
seqExamples8 :: Symbolic ()
seqExamples8 = do
  [a, b, c :: SList Integer] <- sLists ["a", "b", "c"]
  constrain $ b `L.isPrefixOf` a
  constrain $ c `L.isSuffixOf` a
  constrain $ L.length a .== L.length b + L.length c
  constrain $ sNot $ a .== b ++ c

-- Generate all length one sequences, to enumerate all and making sure we can parse correctly
seqExamples9 :: IO Bool
seqExamples9 = do m <- allSat $ do (s :: SList Word8) <- sList "s"
                                   -- Each singleton is uniquely determined by its head.
                                   -- Blocking entire sequences stalls on Z3 5.5.0.
                                   allSatPartition "element" (L.head s)
                                   return $ L.length s .== 1

                  let vals :: [Word8]
                      vals = sort $ concat (catMaybes (getModelValues "s" m) :: [[Word8]])

                  return $ vals == [0..255]

run :: Provable a => a -> FilePath -> IO ()
run t gf = do r <- proveWith defaultSMTCfg{verbose=True, redirectVerbose = Just gf} t
              appendFile gf ("\nFINAL OUTPUT:\n" <> show r <> "\n")
        `C.catch` (\(e :: C.SomeException) -> appendFile gf ("\nEXCEPTION:\n" <> show e <> "\n"))

listFloat1 :: Symbolic SBool
listFloat1 = do x :: SFloat <- free "x"
                pure $ L.singleton x .== L.singleton x

listFloat2 :: Symbolic SBool
listFloat2 = do x :: SFloat <- free "x"
                pure $ L.singleton x `L.listEq` L.singleton x

listFloat3 :: Symbolic SBool
listFloat3 = do x :: SFloat <- free "x"
                pure $ L.singleton x .=== L.singleton x
