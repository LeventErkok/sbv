-----------------------------------------------------------------------------
-- |
-- Module    : TestSuite.Basics.QRem
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Test suite for Examples.Basics.QRem
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Wall -Werror #-}

module TestSuite.Basics.QRem(tests) where

import qualified Data.SBV.Dynamic as D
import Test.Tasty.HUnit (assertEqual)
import Utils.SBVTestFramework

tests :: TestTree
tests =
  testGroup "Basics.QRem"
    [ testCase "qremW8" (assertIsThm (qrem :: SWord8   -> SWord8   -> SBool))
    , testCase "qremI8" (assertIsThm (qrem :: SInt8    -> SInt8    -> SBool))
    , testCase "qremI"  (assertIsThm (qrem :: SInteger -> SInteger -> SBool))
    , dynamicDivision
    ]

-- The Dynamic API exposes SMT-LIB division. Check the solver with two
-- pinned variables, then replace either or both operands with literals.
dynamicDivision :: TestTree
dynamicDivision = testGroup "dynamicDivision" $
  [ testGroup opName
      [ testCase "concrete" $ mapM_ (concrete op) cases
      , testCase "symbolic" $ checkSolver op False False
      , testCase "literal dividend" $ checkSolver op True False
      , testCase "literal divisor" $ checkSolver op False True
      , testCase "unbounded zero divisor stays symbolic" $
          assertEqual "div by zero" Nothing $ D.svAsInteger (op (int 5) (int 0))
      , testCase "Euclidean division" $
          assertEqual "div (-7) (-3)" (Just 3) $ D.svAsInteger (op (int (-7)) (int (-3)))
      ]
  | (opName, op) <- [("svQuot", D.svQuot), ("svDivide", D.svDivide)]
  ] ++ [testCase "typed quotient still returns zero" $ assertIsThm $
          \x y -> y .== 0 .=> sQuotRem x y .== (0, x :: SInt8)]
  where int = D.svInteger D.KUnbounded

        cases = [(D.KBounded False 8,    5,   0, 255)
                ,(D.KBounded False 8,    0,   0, 255)
                ,(D.KBounded True  8,    5,   0,  -1)
                ,(D.KBounded True  8,   -5,   0,   1)
                ,(D.KBounded True  8,    0,   0,  -1)
                ,(D.KBounded True  1,   -1,   0,  -1)
                ,(D.KBounded True  8, -128,  -1, -128)
                ,(D.KBounded True  8,   -7,   3,  -2)]

        concrete op (k, a, b, q) =
          assertEqual (show (k, a, b)) (Just q) $ D.svAsInteger (op (D.svInteger k a) (D.svInteger k b))

        checkSolver op literalX literalY = do
          r <- D.satWith z3 $ foldr D.svAnd D.svTrue <$> mapM check cases
          case r of
            SatResult Satisfiable{} -> pure ()
            _                       -> assertFailure (show r)
          where check (k, a, b, q) = do
                  x <- D.svNewVar_ k
                  y <- D.svNewVar_ k
                  let num = D.svInteger k
                      res = op (if literalX then num a else x) (if literalY then num b else y)
                  pure $ (x `D.svEqual` num a) `D.svAnd` (y `D.svEqual` num b)
                         `D.svAnd` (res `D.svEqual` num q)

-- check: if (a, b) = x `quotRem` y then x = y*a + b
-- same is also true for divMod
-- being careful about y = 0. When divisor is 0, then quotient is
-- defined to be 0 and the remainder is the numerator
qrem :: (Num a, EqSymbolic a, SDivisible a) => a -> a -> SBool
qrem x y = ite (y .== 0)
               ((0, x) .== (q, r) .&& (0, x) .== (d, m))
               (x .== y * q + r .&& x .== y * d + m)
  where (q, r) = x `sQuotRem` y
        (d, m) = x `sDivMod` y
