/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.RadiusCancellation

open Filter Topology FormalMultilinearSeries AdditiveCombinatorics RealSeries
open scoped NNReal ENNReal

-- An exceptional initial coefficient has no effect; the later signs may alternate.
example : (ofScalars ℝ (fun n : ℕ => if n = 0 then 0 else 3 * (-1 : ℝ) ^ n)).radius = 1 := by
  apply radius_one_of_eventually_abs_eq (c := 3) (by norm_num)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [hn.ne', abs_mul]

-- Absolute convergence at radius two, outside the radius of each summand.
example : ∃ f g : ℕ → ℝ, (ofScalars ℝ f).radius = 1 ∧ (ofScalars ℝ g).radius = 1 ∧
    Summable (fun n => |f n + g n| * (2 : ℝ) ^ n) := by
  obtain ⟨f, g, hf, hg, hsum⟩ := exists_radius_one_add_radius_top
  refine ⟨f, g, hf, hg, ?_⟩
  have ht : ((2 : ℝ≥0) : ℝ≥0∞) < (ofScalars ℝ (fun n => f n + g n)).radius := by simp [hsum]
  simpa [ofScalars_norm, Real.norm_eq_abs] using (ofScalars ℝ (fun n => f n + g n)).summable_norm_mul_pow ht

-- The same phenomenon for the actual Cauchy coefficients, not pairwise coefficient products.
example : ∃ f g : ℕ → ℝ, (ofScalars ℝ f).radius = 1 ∧ (ofScalars ℝ g).radius = 1 ∧
    Summable (fun n => |sumConv f g n| * (2 : ℝ) ^ n) := by
  obtain ⟨f, g, hf, hg, hprod⟩ := exists_radius_one_sumConv_radius_top
  refine ⟨f, g, hf, hg, ?_⟩
  have ht : ((2 : ℝ≥0) : ℝ≥0∞) < (ofScalars ℝ (sumConv f g)).radius := by simp [hprod]
  simpa [ofScalars_norm, Real.norm_eq_abs] using (ofScalars ℝ (sumConv f g)).summable_norm_mul_pow ht
