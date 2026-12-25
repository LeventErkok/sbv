-----------------------------------------------------------------------------
-- |
-- Module    : BenchSuite.Queries.Communication
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Initial program submission, parsing solver replies and reading models.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module BenchSuite.Queries.Communication(benchmarks) where

import Control.DeepSeq (force)
import Control.Exception (evaluate)
import Control.Monad (forM, forM_, replicateM_)

import Data.SBV
import Data.SBV.Control
import Data.SBV.Internals (parseSExpr)
import BenchSuite.Bench.Bench

benchmarks :: Runner
benchmarks = rGroup [ runIO "Submit.integers" $ runSMT $ do
                        forM_ [1..4096 :: Integer] $ \i -> do
                          x <- sInteger_
                          constrain $ x .== literal i
                        query (pure ())
                    , runPure "Parse.integers" parseSExpr (reply show)
                    , runPure "Parse.binary"   parseSExpr (reply (const "#b10110000110011010010101010101011"))
                    , runPure "Parse.hex"      parseSExpr (reply (const "#xdeadbeef"))
                    , runIO "ModelReads.getValue"  $ readInputs z3 (mapM getValue)
                    , runIO "ModelReads.getModel"  $ readInputs z3 (const getModel)
                    , runIO "ModelReads.bindings"  $ readInputs z3{validateModel = True} (const getModel)
                    ]
  where reply value = "(" ++ unwords ["(s" ++ show i ++ " " ++ value i ++ ")" | i <- [1..64 :: Int]] ++ ")"

        -- Interleave inputs and constraints so that SV indices differ from
        -- input positions. Force each reply before requesting the next.
        readInputs cfg readValues = runSMTWith cfg $ do
          xs <- forM [1..512 :: Integer] $ \i -> do
            x <- sInteger_
            constrain $ x .== literal i
            pure x
          query $ do
            ensureSat
            replicateM_ 8 $ readValues xs >>= io . evaluate . force
