-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.GenTest.GenTests
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test-suite for generating tests
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.GenTest.GenTests(tests) where

import Control.Exception (bracket)
import System.Random

import Data.SBV.Tools.GenTest
import Utils.SBVTestFramework

-- genTest draws from the global generator. Generate the shared vectors before
-- Tasty starts other tests that draw from the same generator.
tests :: IO TestTree
tests = do
   vectors <- bracket getStdGen setStdGen $ \_ -> do
                 setStdGen (mkStdGen 0)
                 genTest 10 $ do x <- sWord32 "x"
                                 y <- sWord32 "y"
                                 pure (x+y, x-y, x*y)

   let render style = pure (renderTest style vectors)
   pure $ testGroup "GenTest.GenTests"
      [ goldenString "tgen_haskell" $ render (Haskell "haskTest")
      , goldenString "tgen_haskell_mixed" $
          renderTest (Haskell "mixed") <$> genTest 1 (pure (3 :: SInt8, 5 :: SWord16, 2/3 :: SReal))
      , goldenString "tgen_c"       $ render (C "CTest")
      , goldenString "tgen_forte"   $ render (Forte "ForteTest" True ([32,32], [32,32,32]))
      ]
