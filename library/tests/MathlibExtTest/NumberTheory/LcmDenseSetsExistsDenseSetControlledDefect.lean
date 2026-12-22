/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LcmDenseSetsExistsDenseSetControlledDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MetaMathlibExt

-- At parameter one, absorb the vanishing error into a fixed bound.
example : ∃ K M : ℝ, 0 < K ∧ 0 < M ∧ ∃ A : Set ℕ, ∀ᶠ x in atTop,
    lcmDenseGrowthF 1 x ≤ recipSumUpTo A x * K ∧
    recipSumUpTo A x ≤ K * lcmDenseGrowthF 1 x ∧ lcmDefect A x ≤ M := by
  obtain ⟨C, hC, h⟩ := exists_dense_set_controlled_defect
  obtain ⟨A, ⟨K, hK, hS⟩, e, he, hD⟩ := h 1 zero_lt_one
  refine ⟨K, C * Real.exp (Real.exp 2), hK, by positivity, A, ?_⟩
  filter_upwards [hS, hD, he.eventually (gt_mem_nhds zero_lt_one)] with x hx hd he'
  refine ⟨(div_le_iff₀ hK).mp hx.1, hx.2, hd.trans ?_⟩
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

-- Any positive defect threshold can be met while retaining two-sided growth.
example (δ : ℝ) (hδ : 0 < δ) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∃ A : Set ℕ, ∀ᶠ x in atTop,
      lcmDenseGrowthF b x / K ≤ recipSumUpTo A x ∧
      recipSumUpTo A x ≤ K * lcmDenseGrowthF b x ∧ lcmDefect A x < δ := by
  obtain ⟨C, hC, h⟩ := exists_dense_set_controlled_defect
  let r := δ / (2 * C)
  let b := Real.sqrt (Real.log (1 + r) / Real.exp 2)
  have hr : 0 < r := by unfold r; positivity
  have hp := Real.log_pos (show 1 < 1 + r by linarith)
  have hb : 0 < b := by unfold b; positivity
  have heq : Real.exp (Real.exp 2 * b ^ 2) = 1 + r := by
    unfold b
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (Real.exp_pos 2).ne',
      Real.exp_log (by positivity)]
  obtain ⟨A, ⟨K, hK, hS⟩, e, he, hD⟩ := h b hb
  refine ⟨b, K, hb, hK, A, ?_⟩
  filter_upwards [hS, hD, he.eventually (gt_mem_nhds hr)] with x hx hd he'
  refine ⟨hx.1, hx.2, hd.trans_lt ?_⟩
  rw [heq]
  have : C * (r + r) = δ := by unfold r; field_simp; ring
  exact (mul_lt_mul_of_pos_left (by linarith : 1 + r - 1 + e x < r + r) hC).trans_eq this
