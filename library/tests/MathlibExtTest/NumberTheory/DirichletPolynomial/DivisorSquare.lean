/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletPolynomial.DivisorSquare

open MetaMathlibExt.DirichletPolynomial Finset

-- Each signed divisor sum has absolute value at most the number of divisors.
example (M : ℕ) :
    ∑ n ∈ Icc 1 M, (∑ h ∈ n.divisors, (-1 : ℝ) ^ h) ^ 2 ≤ M * (1 + Real.log M) ^ 3 := by
  refine (sum_le_sum fun n _ ↦ ?_).trans (sum_card_divisors_sq_le M)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp)
