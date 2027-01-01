/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BinomialColumnBound
import Mathlib.Tactic.NormNum

open Finset Real

-- The first admissible pair has a single entry.
example : √(∑ i ∈ Ico 0 1, (i.choose 0 : ℝ) ^ 2) ≤ 1 := by
  simpa only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, mul_zero, zero_add,
    div_one, sqrt_one, one_mul] using (sqrt_sum_choose_sq_le (r := 1) (h := 0) le_rfl le_rfl).1

-- The whole zero column is included.
example : √(∑ i ∈ Ico 0 5, (i.choose 0 : ℝ) ^ 2) ≤ √5 := by
  have h := sqrt_sum_choose_sq_le (r := 5) (h := 0) (by decide) (by decide)
  simpa only [Nat.cast_ofNat, pow_zero, one_mul] using h.1.trans h.2

-- The last summand contributes 9, and the middle square root uses real division.
example : √14 ≤ 3 * √(5 / 3) ∧ 3 * √(5 / 3) ≤ 4 / √3 * √4 := by
  have h := sqrt_sum_choose_sq_le (r := 4) (h := 1) (by decide) (by decide)
  have hI : Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [hI, Nat.choose] at h ⊢
  exact h

-- The diagonal column has just the final term.
example : 1 ≤ ((4 : ℝ) / √3) ^ 3 * √4 := by
  have h := (sqrt_sum_choose_sq_le (r := 4) (h := 3) (by decide) (by decide)).2
  norm_num [Nat.choose] at h ⊢
  exact h

#print axioms Real.sqrt_sum_choose_sq_le
