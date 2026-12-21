/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegBPowLucasAB

open MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

namespace MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegBPowLucasAB

-- For `n = 2`: `b² L₁ - b L₃ + L₅ = F₆`, spelled out at `(a, b) = (1, 1)`.
example : (∑ i ∈ Finset.range 3, (-1 : ℂ) ^ (2 - i) * lucasAB 1 1 (2 * i + 1)) = fibAB 1 1 6 :=
  (sum_neg_b_pow_lucasAB 1 1 one_ne_zero 2).1

-- The even-indexed sum at `(a, b) = (2, 3)` and `n = 1`.
example : (∑ i ∈ Finset.range 2, (-3 : ℂ) ^ (1 - i) * lucasAB 2 3 (2 * i)) =
    fibAB 2 3 3 + (-3) ^ 1 :=
  (sum_neg_b_pow_lucasAB 2 3 (by norm_num) 1).2

-- The recurrence at `n = 0` is `L₀ = F₁ + 1`.
example : lucasAB 5 7 0 = fibAB 5 7 1 + 1 := by
  simpa using (sum_neg_b_pow_lucasAB 5 7 (by norm_num) 0).2

-- Independently evaluate the shifted odd and even sums at m = n = 1.
example :
    (∑ i ∈ Finset.range 2, (-3 : ℂ) ^ (1 - i) * lucasAB 2 3 (2 * (i + 1) + 1)) = 164 ∧
    (∑ i ∈ Finset.range 2, (-3 : ℂ) ^ (1 - i) * lucasAB 2 3 (2 * (i + 1))) = 52 := by
  constructor <;> norm_num [Finset.sum_range_succ, lucasAB_add_two]

-- The additive Fibonacci forms and the product forms give the same concrete values.
example :
    fibAB 2 3 6 + (-1) ^ 1 * (3 : ℂ) ^ 2 * fibAB 2 3 2 = 164 ∧
    fibAB 2 3 3 * lucasAB 2 3 3 + (-1) ^ 1 * (3 : ℂ) ^ 2 * fibAB 2 3 1 * lucasAB 2 3 1 = 164 ∧
    fibAB 2 3 5 + (-1) ^ 1 * (3 : ℂ) ^ 2 * fibAB 2 3 1 = 52 ∧
    fibAB 2 3 3 * lucasAB 2 3 2 + (-1) ^ 1 * (3 : ℂ) ^ 2 * fibAB 2 3 1 * lucasAB 2 3 0 = 52 := by
  norm_num [fibAB_add_two, lucasAB_add_two]

-- The public result also applies when the discriminant vanishes.
example :
    (∑ i ∈ Finset.range (1 + 1), (-(-1) : ℂ) ^ (1 - i) * lucasAB 2 (-1) (2 * (i + 1))) =
      fibAB 2 (-1) 3 * lucasAB 2 (-1) 2 +
        (-1) ^ 1 * (-1 : ℂ) ^ (1 + 1) * fibAB 2 (-1) 1 * lucasAB 2 (-1) 0 :=
  ((sum_neg_b_pow_lucasAB_shift 2 (-1) (by norm_num) 1 1).2 (by decide)).2

end MathlibExtTest.NumberTheory.Recurrences.ABFibonacciIdentitiesSumNegBPowLucasAB
