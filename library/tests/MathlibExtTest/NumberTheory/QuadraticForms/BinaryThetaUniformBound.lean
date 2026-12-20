/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryThetaUniformBound

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.BinaryThetaUniformBound`. -/

open MetaMathlibExt

namespace BinaryThetaUniformBoundTest

#check @exists_norm_binaryTheta_sub_one_le
#check @exists_integral_rpow_mul_norm_binaryTheta_sub_one_le

/-- At `z = i` (so `|Re z| ≤ 1/2`, `Im z = 1`), `Θ_i(t) - 1` decays exponentially in `t`. -/
example : ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 1 ≤ t →
    ‖binaryTheta Complex.I t - 1‖ ≤ (1 + 2 / κ) ^ 2 * Real.exp (-κ * (t - 1)) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_binaryTheta_sub_one_le (y₀ := 1) one_pos
  refine ⟨κ, hκ, fun t ht => ?_⟩
  have := h Complex.I (by simp) (by simp) (by simp) t ht
  simpa using this

end BinaryThetaUniformBoundTest
