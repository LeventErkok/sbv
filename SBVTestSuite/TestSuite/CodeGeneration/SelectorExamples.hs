-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.CodeGeneration.SelectorExamples
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Gold files pin source lines. Append new examples below the existing ones.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE QuasiQuotes       #-}
{-# LANGUAGE TemplateHaskell   #-}
{-# LANGUAGE TypeApplications  #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.CodeGeneration.SelectorExamples (projectField, guardedCase, tupleCase) where

import Data.SBV
import qualified Data.SBV.Maybe as SM
import Data.SBV.Tools.CodeGen

data Shape = Point | Circle Word8 | Rectangle Word8 Word8 deriving Show
data Tree  = Leaf Word8 | Node Tree Tree deriving Show

mkSymbolic [''Shape, ''Tree]

-- | The guard-first case is safe for either input. The other cases must
-- report the wrong constructor when the input is invalid.
projectField :: SBVCodeGen ()
projectField = do
  valid <- cgInput "valid" :: SBVCodeGen SBool
  mode  <- cgInput "mode"  :: SBVCodeGen SWord8
  let m      = ite valid (SM.sJust (4 :: SInteger)) SM.sNothing
      large  = SM.fromJust m * 2 .> 5
      shape  = ite valid (sRectangle 7 9) (sCircle 7)
      tree   = ite valid (sNode (sLeaf 7) (sLeaf 9)) (sLeaf 7)
      array  = ite valid (SM.sJust (constArray 7 :: SArray Word8 Word32)) SM.sNothing
  cgReturn $ select [ SM.isJust m .&& large
                    , large .&& SM.isJust m
                    , large
                    , getRectangle_1 shape .== 7
                    , isLeaf (getNode_1 tree)
                    , readArray (SM.fromJust array) 0 .== 7
                    ] sFalse mode

-- | The two guards leave Just 2 unmatched.
guardedCase :: SMaybe Word8 -> SWord8
guardedCase m = [sCase| m of
                         Just y | y .< 2 -> y
                         Just y | y .> 2 -> y
                         Nothing         -> 0 |]

-- | Both alternatives match a pair, but only the keys 0 and 1 are covered.
tupleCase :: STuple Word8 Word8 -> SWord8
tupleCase t = [sCase| t of
                       (0, x) -> x
                       (1, x) -> x + 1 |]
