/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.BigOperators.MultiplicityProductBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the product of positive multiplicities -/

open Finset

/-- The empty product and the bound with zero exponent are both one. -/
example : (∏ i : Fin 0, ((fun _ => 1 : Fin 0 → ℕ) i : ℝ)) ≤ (3 : ℝ) ^ (0 : ℝ) := by
  simpa only [Nat.cast_zero, mul_zero, sub_zero, min_self, zero_div] using
    prod_le_three_rpow_of_sum_eq (d := 0) (fun _ : Fin 0 => 1) (fun _ => le_rfl) (by simp)

/-- When all multiplicities are one, $2d-2r$ is zero. -/
example : (∏ _ : Fin 4, (1 : ℝ)) ≤ (3 : ℝ) ^ (0 : ℝ) := by
  have h := prod_le_three_rpow_of_sum_eq (d := 4) (fun _ : Fin 4 => 1)
    (fun _ => le_rfl) (by simp)
  convert h using 1 <;> norm_num

/-- The exponent $2/3$ comes from the second bound and is not truncated. -/
example : (2 : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) := by
  have h := prod_le_three_rpow_of_sum_eq (d := 4) ![1, 1, 2] (by decide)
    (by norm_num [Fin.sum_univ_succ])
  norm_num [Fin.prod_univ_succ, min_def] at h
  exact h

/-- Two factors of three attain the bound with exponent $d/3$. -/
example : (9 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) := by
  have h := prod_le_three_rpow_of_sum_eq (d := 6) (fun _ : Fin 2 => 3)
    (fun _ => by decide) (by norm_num)
  convert h using 1 <;> norm_num
