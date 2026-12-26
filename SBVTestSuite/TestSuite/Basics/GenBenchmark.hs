-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.GenBenchmark
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test the generateSMTBenchmark function.
-----------------------------------------------------------------------------

{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.GenBenchmark(tests)  where

import Utils.SBVTestFramework
import qualified Data.SBV.List as L
import Documentation.SBV.Examples.TP.SortHelpers (nonDecreasing)

-- Test suite
tests :: TestTree
tests =
  testGroup "Basics.genBenchmark"
    [ goldenString "genBenchMark1" $ gen generateSMTBenchmarkProof (\x -> x .== (x+1::SWord8))
    , goldenString "genBenchMark2" $ gen generateSMTBenchmarkSat   (\x -> x .== (x+1::SWord8))
    -- The tuple patterns in foldr and zip cover all inputs. Keep the final
    -- branch free of extra tests and unmatched-case constants.
    , goldenString "sCaseFoldrZip" $ gen generateSMTBenchmarkSat $
        \(xs :: SList Integer) (ys :: SList Word8) ->
              L.foldr ((+) @SInteger) 0 xs .== 3
          .&& L.foldr ((+) @SWord8)   0 ys .== 4
          .&& L.length (L.zip xs ys) .> 1
    -- MergeSort needs an explicit branch around the recursive call even
    -- though the exhaustive list patterns need no fallback constant.
    , goldenString "sCaseNonDecreasing" $ gen generateSMTBenchmarkSat (nonDecreasing @Integer)
    ]
    where gen generator f =
                -- the first line is time-stamp, get rid of it so test is repeatable
                unlines . drop 1 . lines <$> generator f
