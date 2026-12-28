/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.RadialLogarithmicIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cutoffs, signs and the uniform constant for the planar logarithmic kernel -/

open Filter MathlibExt.Analysis.PotentialTheory
open scoped Topology

namespace MathlibExtTest.Analysis.PotentialTheory.RadialLogarithmicIntegral

-- Removing a positive cutoff recovers the integral with its original sign.
example {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    Tendsto (fun a => ∫ s in a..r, s * Real.log s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..r, s * Real.log s)) := by
  obtain ⟨_, _, h, heq, _⟩ := radial_logarithmic_integral hr hr'
  rw [← heq] at h
  simpa only [neg_neg] using h.neg

-- At a quarter radius, both coefficients are visible.
example : -(∫ s in (0 : ℝ)..(1 / 4 : ℝ), s * Real.log s) = Real.log 2 / 16 + 1 / 64 := by
  have h := radial_logarithmic_integral (r := 1 / 4) (by norm_num) (by norm_num)
  have hl : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  rw [h.2.2.2.1, hl]
  ring

-- The normalized integral is positive and bounded by the same constant at every radius.
example {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    -(∫ s in (0 : ℝ)..r, s * Real.log s) / (r ^ 2 * |Real.log r|) ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨_, _, _, heq, hle⟩ := radial_logarithmic_integral hr hr'
  have hl : Real.log r < 0 := Real.log_neg hr (by linarith)
  have hd := mul_pos (sq_pos_of_pos hr) (abs_pos.mpr hl.ne)
  refine ⟨div_pos ?_ hd, (div_le_one₀ hd).mpr hle⟩
  rw [heq]
  exact add_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (half_pos (sq_pos_of_pos hr))) hl)
    (div_pos (sq_pos_of_pos hr) (by norm_num))

end MathlibExtTest.Analysis.PotentialTheory.RadialLogarithmicIntegral
