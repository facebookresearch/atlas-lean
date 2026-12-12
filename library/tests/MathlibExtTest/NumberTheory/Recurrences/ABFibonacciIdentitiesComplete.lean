/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesComplete
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesComplete

open MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted
open MetaMathlibExt (powOmega unitaryConv multiplicativeOfPrimePowers)

-- Positive checks at concrete parameters for all four theorems.

example : horadamAB 1 1 ((-1 : ℂ) ^ 2) 0 4 = (-1) ^ 2 * 1 ^ 3 * fibAB 1 1 3 :=
  (horadamAB_neg_pow_zero 1 1 2).1 3

example : horadamAB 2 3 ((-3 : ℂ) ^ 1) 0 0 = (-1) ^ 1 * 3 ^ 2 * (3 : ℂ)⁻¹ :=
  (horadamAB_neg_pow_zero 2 3 1).2 (by norm_num)

example :
    (powOmega (4 : ℂ) * powOmega (1 : ℂ)) (2 ^ 3) = fibAB 5 (-4) 4 ∧
      unitaryConv (powOmega (4 : ℂ)) (powOmega (1 : ℂ)) (2 ^ 3) = lucasAB 5 (-4) 3 := by
  have h := (fibLucas_arithmeticFunction_identities 5 (-4) 4 1 2
    (by norm_num) (by norm_num) (by norm_num)).1 2 3 Nat.prime_two
  simpa using h

example :
    ∑ i ∈ Finset.Icc 1 3, lucasAB 3 (-2) (3 - i) * fibAB 1 1 i =
      ((2 : ℂ) ^ 4 - 2 * fibAB 1 1 4 - 1 * fibAB 1 1 3) / (2 ^ 2 - 1 * 2 - 1) +
        ((1 : ℂ) ^ 4 - 1 * fibAB 1 1 4 - 1 * fibAB 1 1 3) / (1 ^ 2 - 1 * 1 - 1) :=
  sum_lucasAB_mul_fibAB 3 (-2) 1 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 3

example :
    ((1 : ℂ) ^ 2 + 4 * 1) * ∑ i ∈ Finset.range 5, fibAB 1 1 i * fibAB 1 1 (4 - i) =
      (4 + 1) * lucasAB 1 1 4 - 2 * fibAB 1 1 5 :=
  disc_mul_sum_fibAB_mul_fibAB 1 1 4

-- Degenerate discriminant Δ = 0 check for `disc_mul_sum_fibAB_mul_fibAB`.
example :
    ((2 : ℂ) ^ 2 + 4 * (-1)) * ∑ i ∈ Finset.range 4, fibAB 2 (-1) i * fibAB 2 (-1) (3 - i) =
      (3 + 1) * lucasAB 2 (-1) 3 - 2 * fibAB 2 (-1) 4 :=
  disc_mul_sum_fibAB_mul_fibAB 2 (-1) 3

-- Negative check: `b ≠ 0` is necessary for the `m = 0` identity of `horadamAB_neg_pow_zero`
-- at `n = 0`.
example : horadamAB 1 0 ((-(0 : ℂ)) ^ 0) 0 0 ≠ (-1) ^ 0 * 0 ^ 1 * (0 : ℂ)⁻¹ := by
  simp [horadamAB]

end MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesComplete
