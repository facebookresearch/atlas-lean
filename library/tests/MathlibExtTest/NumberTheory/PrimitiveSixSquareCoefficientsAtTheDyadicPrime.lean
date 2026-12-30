/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveSixSquareCoefficientsAtTheDyadicPrime

import Mathlib

open Finset

example :
    let χ (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
    let R (n : ℕ) := ∑ d ∈ n.divisors, (16 * χ (n / d) - 4 * χ d) * (d : ℤ) ^ 2
    ((List.range' 1 200).map R).sum = 41775800 :=
  MetaMathlibExt.primitive_six_square_coefficients_at_the_dyadic_prime.2.2.2.1
