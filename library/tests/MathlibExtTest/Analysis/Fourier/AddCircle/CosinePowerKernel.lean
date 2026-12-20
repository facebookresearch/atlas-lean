/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.CosinePowerKernel

/-! # Tests for the cosine-power kernel -/

open AddCircle Real MeasureTheory

example (n : ℕ+) (x : ℝ) : cosinePowerKernel n x =
    (∫ y in Set.Icc (-π) π, (1 + cos y) ^ (n : ℕ))⁻¹ * (1 + cos x) ^ (n : ℕ) := rfl

example (n : ℕ+) : cosinePowerKernel n π = 0 := by
  unfold cosinePowerKernel
  rw [show cos_periodic.lift π = -1 from cos_pi, add_neg_cancel, zero_pow n.ne_zero, mul_zero]

-- The mass is one for ordinary length, not for Haar probability.
example (n : ℕ+) : (∫ x in -π..π, cosinePowerKernel n x) = 1 := by
  have hπ := neg_lt_self pi_pos
  have h : 0 < ∫ y in -π..π, (1 + cos y) ^ (n : ℕ) := by
    refine intervalIntegral.integral_pos hπ
      ((continuous_const.add continuous_cos).pow _).continuousOn
      (fun y _ => pow_nonneg (neg_le_iff_add_nonneg'.mp (neg_one_le_cos y)) _) ?_
    refine ⟨0, ⟨neg_nonpos.mpr pi_pos.le, pi_pos.le⟩, ?_⟩
    rw [cos_zero]
    positivity
  unfold cosinePowerKernel
  rw [intervalIntegral.integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hπ.le]
  exact inv_mul_cancel₀ h.ne'
