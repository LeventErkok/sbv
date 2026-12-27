{-# LANGUAGE TemplateHaskell #-}

module InfixConstructor where

import Data.SBV

data T = Integer :+: Integer deriving Show

mkSymbolic [''T]
