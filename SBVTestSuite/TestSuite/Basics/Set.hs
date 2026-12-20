-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.Set
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test sets.
-----------------------------------------------------------------------------

{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeApplications    #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.Set (tests)  where

import Data.SBV hiding (complement)
import Data.SBV.Set

import Data.SBV.Control

import Data.SBV.Tuple

import qualified Data.Set as Set
import qualified Data.Text as T

import Utils.SBVTestFramework hiding (complement)

data E = A | B | C deriving (Show, Eq, Ord)
mkSymbolic [''E]

type SC = SSet  Integer
type RC = RCSet Integer

cSetAL :: SC
cSetAL = fromList [1,2,3,3,4]

cIntA :: SInteger
cIntA = literal 2

cSetA :: SC
cSetA = singleton $ literal 0

-- Test suite
tests :: TestTree
tests = testGroup "Basics.Set" [
          goldenCapturedIO "set_uninterp1"  $ ta setE1
        , goldenCapturedIO "set_uninterp2"  $ tq setE2
        , goldenCapturedIO "set_compl1"     $ tq $ templateU   cSetAL        complement
        , goldenCapturedIO "set_union1"     $ tq $ templateB   cSetA  cSetA  union
        , goldenCapturedIO "set_intersect1" $ tq $ templateB   cSetA  cSetA  intersection
        , goldenCapturedIO "set_diff1"      $ tq $ templateB   cSetA  cSetA  difference
        , goldenCapturedIO "set_empty1"     $ tq $ templateUB  cSetAL        isEmpty
        , goldenCapturedIO "set_full1"      $ tq $ templateUB  cSetAL        isFull
        , goldenCapturedIO "set_subset1"    $ tq $ templateBB  cSetA  cSetA  isSubsetOf
        , goldenCapturedIO "set_psubset1"   $ tq $ templateBB  cSetA  cSetA  isProperSubsetOf
        , goldenCapturedIO "set_disj1"      $ tq $ templateBB  cSetA  cSetA  disjoint
        , goldenCapturedIO "set_insert1"    $ tq $ templateBE  cIntA  cSetAL insert
        , goldenCapturedIO "set_delete1"    $ tq $ templateBE  cIntA  cSetAL delete
        , goldenCapturedIO "set_member1"    $ tq $ templateBEB cIntA  cSetAL member
        , goldenCapturedIO "set_notMember1" $ tq $ templateBEB cIntA  cSetAL notMember
        , goldenCapturedIO "set_tupleSet"   $ ta setOfTuples
        , rationalSetModels
        ]
    where ta tc goldFile    = record goldFile =<< tc defaultSMTCfg{verbose=True, redirectVerbose=Just goldFile}
          tq tc goldFile    = record goldFile =<< runSMTWith defaultSMTCfg{verbose=True, redirectVerbose=Just goldFile} tc
          record goldFile r = appendFile goldFile ("\nFINAL:\n" ++ show r ++ "\nDONE!\n")

-- Supply the get-value reply with echo so we can test invalid models without
-- depending on a solver violating the asserted set membership constraints.
rationalSetModels :: TestTree
rationalSetModels = testGroup "rational set models"
   [ testCase "irrational nonmember" $ do
        s <- readSet (store oneThird root "false")
        showsAs s "{1 % 3}"
   , testCase "irrational member" $ reject $ readSet (store oneThird root "true")
   , testCase "overwritten membership" $ do
        s <- readSet (store (store oneThird root "true") root "false")
        showsAs s "{1 % 3}"
   , testCase "irrational field of a member" $ reject $ readTupleSet "true"
   , testCase "irrational field of a nonmember" $ do
        s <- readTupleSet "false"
        showsAs s "{}"
   , testCase "universal set" $ reject $ readSet allReals
   , testCase "finite exclusions" $ reject $ readSet (store allReals root "false")
   , testCase "truncated decimal is inconclusive" $
        expectSBVError ["Data.SBV.interpretSet", "Unexpected value for kind"] $ readSet (store oneThird "0.333?" "false")
   , testCase "irrational member of a set of reals" $ do
        s <- reply @AlgReal (store noReals root "true")
        case s of
          RegularSet vs | [AlgPolyRoot{}] <- Set.toList vs -> pure ()
          _ -> assertFailure $ "Expected a singleton containing sqrt 2, got " ++ show s
   ]
  where root = "(root-obj (+ (^ x 2) (- 2)) 2)"  -- sqrt 2
        noReals  = "((as const (Array Real Bool)) false)"
        allReals = "((as const (Array Real Bool)) true)"
        oneThird = store noReals "(/ 1.0 3.0)" "true"
        store s key value = "(store " ++ s ++ " " ++ key ++ " " ++ value ++ ")"
        reject = expectSBVError ["Data.SBV.interpretSet", "Invalid set model", "irrational"]
        readSet = reply @Rational
        readTupleSet = reply @(Integer, Rational) . store noPairs ("(mkSBVTuple2 1 " ++ root ++ ")")
        noPairs = "((as const (Array (SBVTuple2 Int Real) Bool)) false)"
        reply :: forall a. (SymVal a, Ord a) => String -> IO (RCSet a)
        reply value = runSMTWith cfg $ do
          s <- sSet "s"
          query $ ensureSat >> getValue s
          where backend = solver z3
                inject cmd | cmd == T.pack "(get-value (s0))" = T.pack $ "(echo \"((s0 " ++ value ++ "))\")"
                           | True                             = preprocess backend cmd
                -- Z3 otherwise quotes the echoed reply as a string.
                cfg = z3{smtLib2Compliant = False, solver = backend{preprocess = inject}}

setE1 :: SMTConfig -> IO AllSatResult
setE1 cfg = allSatWith cfg $ \(_ :: SSet E) -> sTrue

setE2 :: Symbolic (RCSet E, RCSet E)
setE2 = do a :: SSet E <- sSet "a"
           b :: SSet E <- sSet "b"

           constrain $ distinct [a, b]

           query $ do ensureSat
                      (,) <$> getValue a <*> getValue b

templateU :: SC -> (SC -> SC) -> Symbolic (RC, RC, RC, RC, RC)
templateU is f = do a <- sSet "a"

                    constrain $ a .== is

                    let o1 = f a
                        o2 = f o1
                        o3 = o1 `intersection` a
                        o4 = o1 `union`        a

                    query $ do ensureSat
                               (,,,,) <$> getValue a <*> getValue o1 <*> getValue o2 <*> getValue o3 <*> getValue o4

templateB :: SC -> SC -> (SC -> SC -> SC) -> Symbolic (RC, RC, RC, RC, RC, RC)
templateB is1 is2 f = do a <- sSet "a"
                         b <- sSet "b"

                         constrain $ a .== is1
                         constrain $ b .== is2

                         let o1 =            a `f`            b
                             o2 =            a `f` complement b
                             o3 = complement a `f`            b
                             o4 = complement a `f` complement b

                         query $ do ensureSat
                                    (,,,,,) <$> getValue a <*> getValue b <*> getValue o1 <*> getValue o2 <*> getValue o3 <*> getValue o4

templateUB :: SC -> (SC -> SBool) -> Symbolic (RC, Bool, Bool)
templateUB is f = do a <- sSet "a"

                     constrain $ a .== is

                     let o1 = f a
                         o2 = f (complement a)

                     query $ do ensureSat
                                (,,) <$> getValue a <*> getValue o1 <*> getValue o2

templateBB :: SC -> SC -> (SC -> SC -> SBool) -> Symbolic (RC, RC, Bool, Bool, Bool, Bool)
templateBB is1 is2 f = do a <- sSet "a"
                          b <- sSet "b"

                          constrain $ a .== is1
                          constrain $ b .== is2

                          let o1 =            a `f`            b
                              o2 =            a `f` complement b
                              o3 = complement a `f`            b
                              o4 = complement a `f` complement b

                          query $ do ensureSat
                                     (,,,,,) <$> getValue a <*> getValue b <*> getValue o1 <*> getValue o2 <*> getValue o3 <*> getValue o4

templateBE :: SInteger -> SC -> (SInteger -> SC -> SC) -> Symbolic (Integer, RC, RC, RC)
templateBE ic is f = do a <- sInteger "a"
                        b <- sSet     "b"

                        constrain $ a .== ic
                        constrain $ b .== is

                        let o1 = a `f`            b
                            o2 = a `f` complement b

                        query $ do ensureSat
                                   (,,,) <$> getValue a <*> getValue b <*> getValue o1 <*> getValue o2

templateBEB :: SInteger -> SC -> (SInteger -> SC -> SBool) -> Symbolic (Integer, RC, Bool, Bool)
templateBEB ic is f = do a <- sInteger "a"
                         b <- sSet     "b"

                         constrain $ a .== ic
                         constrain $ b .== is

                         let o1 = a `f`            b
                             o2 = a `f` complement b

                         query $ do ensureSat
                                    (,,,) <$> getValue a <*> getValue b <*> getValue o1 <*> getValue o2

setOfTuples :: SMTConfig -> IO SatResult
setOfTuples cfg = satWith cfg $ do
    let x = tuple (empty :: SSet Bool, empty :: SSet Bool)
    y <- free_
    return $ x ./= y

{- HLint ignore module "Reduce duplication" -}
