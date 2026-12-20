/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CatalanHalfShift
import Mathlib.Tactic.NormNum

/-!
# Tests for Catalan sums at the half shift

Check the depth-zero specialization with the smallest allowed exponent and the sign of
the correction when the exponent is even and the odd harmonic depth is positive.
-/

open MetaMathlibExt Real

example : Summable (fun n : ℕ => (catalan n : ℝ) / (4 ^ n * ((n : ℝ) + 1 / 2))) ∧
    ∃ x ∈ eulerSumPeriodAlgebra,
      ((∑' n : ℕ, (catalan n : ℝ) / (4 ^ n * ((n : ℝ) + 1 / 2)) : ℝ) : ℂ) + 4 = π * x := by
  have h := catalan_oddMultipleHarmonic_half_sum_sub_mem_pi_mul 0 1 (by decide)
  norm_num [sub_neg_eq_add] at h ⊢
  exact h

example : ∃ x ∈ eulerSumPeriodAlgebra,
    ((∑' n : ℕ, (catalan n : ℝ) * oddMultipleHarmonic 2 n /
      (4 ^ n * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) - 32 = π * x := by
  have h := (catalan_oddMultipleHarmonic_half_sum_sub_mem_pi_mul 2 2 (by decide)).2
  norm_num at h ⊢
  exact h
