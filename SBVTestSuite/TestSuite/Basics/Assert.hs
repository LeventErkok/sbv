-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Assert
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test the sAssert feature.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleContexts #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Assert(tests) where

import Utils.SBVTestFramework

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Assert"
   [ goldenCapturedIO "safe1" $ t $ \x -> sAssert Nothing "safe1" (x .> (2::SInteger)) (x .== 12)
   , goldenCapturedIO "safe2" $ t $ \x -> sAssert Nothing "safe2" (x .> (2::SInteger)) (12::SInteger)
   , testCase "safe ignores unregistered objectives" $ do
       results <- safeWith cvc5 $ do
         x <- sInteger "x"
         constrain $ x .>= -1 .&& x .<= 1
         maximize "largest" x
         output $ sAssert Nothing "nonnegative" (x .>= 0) x
       case results of
         [SafeResult (_, "nonnegative", r@Satisfiable{})] ->
           assert $ getModelValue "x" r == Just (-1 :: Integer) && null (getModelObjectives r)
         _ -> assertFailure (show results)
   , testCase "safe restores symbolic tables between assertions" $ do
       results <- safe $ \x ->
         let entry = select [x + 1, x + 2] (0 :: SInteger) x
         in sAssert Nothing "first entry"  (x .== 0 .=> entry .== 1) $
            sAssert Nothing "second entry" (x .== 1 .=> entry .== 3) entry
       assert $ length results == 2 && all isSafe results
   ]
   where t tc goldFile = do r <- safeWith z3{verbose=True, redirectVerbose=Just goldFile} tc
                            appendFile goldFile ("\n FINAL: " ++ show r ++ "\nDONE!")
