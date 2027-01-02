/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.ThetaLogPower

open Filter Chebyshev

-- Return to the ordinary argument and remove the normalization.
example : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |theta x - x| ≤ C / Real.log x ^ 3 * x := by
  obtain ⟨C, _, h⟩ := MetaMathlibExt.ThetaEstimate.normalizedThetaError_bound
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually h, eventually_gt_atTop 0] with x hx hp
  rwa [normalizedThetaError, Real.exp_neg, Real.exp_log hp, ← div_eq_mul_inv,
    div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp] at hx
