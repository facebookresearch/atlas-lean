/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.DyadicSineSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Real Filter
open scoped Topology NNReal

-- The doubling formula includes the first sine harmonic, not a constant term.
example : dyadicSineSeries (π / 4) = 1 / 2 := by
  have hz : dyadicSineSeries π = 0 := by
    have hs (k : ℕ) : sin ((2 : ℝ) ^ (k + 1) * π) = 0 := by
      exact_mod_cast sin_nat_mul_pi (2 ^ (k + 1))
    simp [dyadicSineSeries, hs]
  have h₁ := two_mul_dyadicSineSeries (π / 2)
  have h₂ := two_mul_dyadicSineSeries (π / 4)
  rw [show 2 * (π / 2) = π by ring, hz, sin_pi] at h₁
  rw [show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two] at h₂
  linarith

example : ¬ DifferentiableAt ℝ dyadicSineSeries (-3 * π / 8) := by
  convert not_differentiableAt_dyadicSineSeries (-3) 3 using 2
  norm_num

-- Linear growth of the slopes rules out any common Lipschitz constant.
example (K : ℝ≥0) : ¬ LipschitzWith K dyadicSineSeries := by
  intro hK
  have hz : dyadicSineSeries 0 = 0 := by simp [dyadicSineSeries]
  have hk : Tendsto (fun n : ℕ => (K : ℝ) / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K : ℝ)
  have hbad : (1 : ℝ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_dyadicSineSeries_normalized_slope hk
    filter_upwards [eventually_gt_atTop 0] with n hn
    let u : ℝ := π / 2 ^ n
    have hu : 0 < u := by dsimp [u]; positivity
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := hK.dist_le_mul u 0
    simp only [Real.dist_eq, hz, sub_zero, abs_of_pos hu] at hb
    change dyadicSineSeries u / (n * u) ≤ (K : ℝ) / n
    rw [div_le_div_iff₀ (mul_pos hN hu) hN]
    nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) hN.le]
  norm_num at hbad
