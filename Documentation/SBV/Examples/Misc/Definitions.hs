-----------------------------------------------------------------------------
-- |
-- Module    : Documentation.SBV.Examples.Misc.Definitions
-- Copyright : (c) Levent Erkok
-- License   : BSD3
-- Maintainer: erkokl@gmail.com
-- Stability : experimental
--
-- Use 'smtFunction' to give the solver a named SMT-LIB definition.
-- We start with a simple arithmetic function, then explore recursion
-- on integers and lists, mutual recursion, and nested recursion.
-- Along the way we look at two ways to compute parity and ask what
-- it takes to prove a property of the result for every integer.
-----------------------------------------------------------------------------

{-# LANGUAGE OverloadedLists #-}
{-# LANGUAGE QuasiQuotes     #-}

{-# OPTIONS_GHC -Wall -Werror #-}

module Documentation.SBV.Examples.Misc.Definitions where

import Data.SBV
import Data.SBV.Tuple

-------------------------------------------------------------------------
-- * Defining a function in SMT-LIB
-------------------------------------------------------------------------

-- | Define a function that adds one. The generated SMT-LIB includes a
-- definition of @add1@, so the solver can use it in either direction.
add1 :: SInteger -> SInteger
add1 = smtFunction "add1" (+1)

-- | Work backwards from the result. Which input gives 5?
--
-- >>> add1Example
-- Satisfiable. Model:
--   x = 4 :: Integer
add1Example :: IO SatResult
add1Example = sat $ do
        x <- sInteger "x"
        pure $ 5 .== add1 x

-------------------------------------------------------------------------
-- * Recursion on integers and lists
-------------------------------------------------------------------------

-- $recursion
-- When the input is symbolic, we don't know how many recursive calls
-- it takes to reach the base case. With 'smtFunction' we can give the
-- solver the recursive definition itself. In the next two examples,
-- SBV can infer what gets smaller at each call.

-- ** Summing the integers up to a bound

-- | Sum the integers from 1 to @x@. Each call decreases @x@ by one
-- until it reaches zero. A nonpositive input gives the empty sum.
sumToN :: SInteger -> SInteger
sumToN = smtFunction "sumToN" $ \x -> [sCase| x of
                                         _ | x .<= 0 -> 0
                                         _           -> x + sumToN (x - 1)
                                      |]

-- | Ask the solver for the sum up to 5.
--
-- >>> sumToNExample
-- Satisfiable. Model:
--   s0 =  5 :: Integer
--   s1 = 15 :: Integer
sumToNExample :: IO SatResult
sumToNExample = sat $ \a r -> a .== 5 .&& r .== sumToN a

-- ** Counting the elements of a list

-- | Here the list gets shorter at each call. The empty list has length
-- zero, and a nonempty list has one more element than its tail.
len :: SList Integer -> SInteger
len = smtFunction "list_length" $ \xs -> [sCase| xs of
                                            []   -> 0
                                            _:ts -> 1 + len ts
                                         |]

-- | Ask the solver for the length of @[1,2,3]@.
--
-- >>> lenExample
-- Satisfiable. Model:
--   s0 = [1,2,3] :: [Integer]
--   s1 =       3 :: Integer
lenExample :: IO SatResult
lenExample = sat $ \a r -> a .== [1,2,3] .&& r .== len a

-------------------------------------------------------------------------
-- * Mutual recursion with a Boolean flag
-------------------------------------------------------------------------

-- $mutual
-- Here @ping@ can call @pong@ and @pong@ can call @ping@. The integer
-- argument can increase, so how do we know the calls stop?
--
-- Both functions make a call only when the flag is true, and pass
-- false to the other function. We use 'smtFunctionWithMeasure' to tell
-- SBV to count a true flag as 1 and a false flag as 0. Every call
-- between the two functions decreases this measure.

-- | Find a positive @x@ for which @ping x True@ is greater than @x@.
--
-- >>> pingPong
-- Satisfiable. Model:
--   s0 = 1 :: Integer
pingPong :: IO SatResult
pingPong = sat $ \x -> x .> 0 .&& ping x sTrue .> x
  where ping :: SInteger -> SBool -> SInteger
        ping = smtFunctionWithMeasure "ping" (\_ y -> ite y 1 (0 :: SInteger), [])
             $ \x y -> [sCase| y of
                           True  -> pong (x+1) (sNot y)
                           False -> x - 1
                        |]

        pong :: SInteger -> SBool -> SInteger
        pong = smtFunctionWithMeasure "pong" (\_ b -> ite b 1 (0 :: SInteger), [])
             $ \a b -> [sCase| b of
                           True  -> ping (a-1) (sNot b)
                           False -> a
                        |]

-------------------------------------------------------------------------
-- * Even and odd numbers
-------------------------------------------------------------------------

-- $parity
-- In 'pingPong' the flag allows just one call between the functions.
-- Now consider a chain of calls whose length depends on the input.
-- Is 3 even? To find out, ask whether 2 is odd, then whether 1 is even,
-- and finally whether 0 is odd. At zero we know the answer.
--
-- We will write this calculation twice, first with two functions that
-- call each other, then with one function that returns both answers.
-- Both versions start by taking the absolute value of a negative input.

-- ** Why the recursion terminates

-- | The call from @-3@ to @3@ leaves the absolute value unchanged.
-- We therefore pair the absolute value with a flag that is 1 for
-- negative inputs and 0 otherwise.
-- The pairs decrease in lexicographic order.
--
-- @
-- input      -3       3       2       1       0
-- measure   (3,1) → (3,0) → (2,0) → (1,0) → (0,0)
-- @
parityMeasure :: SInteger -> STuple Integer Integer
parityMeasure x = tuple (abs x, ite (x .< 0) 1 0)

-- ** Two mutually recursive predicates

-- | Zero is even, so @isE 0@ is true and @isO 0@ is false. For a
-- positive input, each predicate asks the other about its predecessor.
-- Here Z3 5.5.0 evaluates both predicates at 20 within the time limit.
--
-- >>> evenOdd
-- Satisfiable. Model:
--   a =    20 :: Integer
--   e =  True :: Bool
--   o = False :: Bool
evenOdd :: IO SatResult
evenOdd = sat $ do setTimeOut 5000
                   a <- sInteger "a"
                   e <- sBool "e"
                   o <- sBool "o"
                   constrain $ a .== 20 .&& e .== isE a .&& o .== isO a
  where isE, isO :: SInteger -> SBool
        isE = smtFunctionWithMeasure "isE" (parityMeasure, [])
            $ \x -> [sCase| x of
                       _ | x .<  0 -> isE (-x)
                       _ | x .== 0 -> sTrue
                       _           -> isO (x - 1)
                    |]
        isO = smtFunctionWithMeasure "isO" (parityMeasure, [])
            $ \x -> [sCase| x of
                       _ | x .<  0 -> isO (-x)
                       _ | x .== 0 -> sFalse
                       _           -> isE (x - 1)
                    |]

-- ** One function returning a pair

-- | Compute both answers together as @(even, odd)@. Start with
-- @(True, False)@ at zero and swap the answers at each step, since
-- consecutive integers have opposite parity. This definition also
-- works on older versions of Z3.
--
-- >>> isEvenOdd (-3)
-- (False,True) :: (SBool, SBool)
--
-- 'parityMeasure' decreases on each recursive call.
isEvenOdd :: SInteger -> STuple Bool Bool
isEvenOdd = smtFunctionWithMeasure "isEvenOdd" (parityMeasure, [])
          $ \x -> [sCase| x of
                     _ | x .<  0 -> isEvenOdd (-x)
                     _ | x .== 0 -> tuple (sTrue, sFalse)
                     _           -> swap (isEvenOdd (x - 1))
                  |]

-- | Select the first component of 'isEvenOdd'.
isEven :: SInteger -> SBool
isEven x = isEvenOdd x ^._1

-- | Select the second component of 'isEvenOdd'.
isOdd :: SInteger -> SBool
isOdd x = isEvenOdd x ^._2

-- | Check the same input as in 'evenOdd' using the two projections.
--
-- >>> evenOdd2
-- Satisfiable. Model:
--   s0 =    20 :: Integer
--   s1 =  True :: Bool
--   s2 = False :: Bool
evenOdd2 :: IO SatResult
evenOdd2 = sat $ \a r1 r2 -> a .== 20 .&& r1 .== isEven a .&& r2 .== isOdd a

-- ** From one input to all integers

-- | We have checked the answers for 20. For every integer we expect
-- exactly one of the predicates to hold. The operator '.<+>' is exclusive or.
evenOrOdd :: SInteger -> SBool
evenOrOdd x = isEven x .<+> isOdd x

-- | Can Z3 prove 'evenOrOdd' for every integer? For a fixed input such as 20,
-- Z3 can unfold 'isEvenOdd' until it reaches zero. For an arbitrary integer
-- there is no fixed bound on the number of unfoldings.
--
-- >>> proveEvenOrOdd
-- Unknown.
--   Reason: timeout
--
-- Z3 5.5.0 ran out of time without finding a proof or a counterexample.
-- See 'Documentation.SBV.Examples.TP.StrongInduction.evenOrOddTP' for a proof
-- of the same claim using strong induction in "Data.SBV.TP".
proveEvenOrOdd :: IO ThmResult
proveEvenOrOdd = prove $ do
   setTimeOut 1000
   x <- sInteger "x"
   pure $ evenOrOdd x

-------------------------------------------------------------------------
-- * Nested recursion in the Ackermann function
-------------------------------------------------------------------------

-- | The parity examples make one recursive call at a time. In the last
-- branch of the Ackermann function, the result of @ack x (y-1)@ becomes
-- the second argument of another call, @ack (x-1)@. The inner call
-- decreases @y@ and the outer call decreases @x@.
ack :: SInteger -> SInteger -> SInteger
ack = smtFunction "ack"
    $ \x y -> [sCase| x of
                 _ | x .<= 0 -> y + 1
                 _ | y .<= 0 -> ack (x - 1) 1
                 _           -> ack (x - 1) (ack x (y - 1))
              |]

-- | For nonnegative @y@ we expect @ack 1 y == y + 2@. Try @y = 5@.
--
-- >>> ack1y
-- Satisfiable. Model:
--   s0 = 5 :: Integer
--   s1 = 7 :: Integer
--
-- For every nonnegative @y@, this identity follows from the inductive
-- proof of 'Documentation.SBV.Examples.TP.Ackermann.petAck'. In that module,
-- @pet@ is the function defined here as 'ack', and @ack@ is Ackermann's
-- original three-argument function. Setting @m = 1@ and @n = y@ gives
-- @pet 1 y + 3 = ack 0 (y + 3) 2 = (y + 3) + 2@.
-- Subtracting 3 gives @pet 1 y = y + 2@.
ack1y :: IO SatResult
ack1y = sat $ \y r -> y .== 5 .&& r .== ack 1 y
