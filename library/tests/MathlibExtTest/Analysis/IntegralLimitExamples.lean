/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.IntegralLimitExamples
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set Topology

-- Dividing the identity by `n + 1`: the integrals `1 / (2 (n + 1))` tend to zero.
example : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  Real.tendsto_integral_div_nat id

-- The damped Gaussian integrals are eventually below `1 / 10`.
example : ∀ᶠ n : ℕ in atTop, ∫ x in (1 : ℝ)..2, Real.exp (-(n * x ^ 2)) < 1 / 10 :=
  Real.tendsto_integral_exp_neg_mul_sq.eventually (gt_mem_nhds (by norm_num))

-- The tents converge to zero at the left endpoint and at the midpoint, but not uniformly.
example : ∃ f : ℕ → ℝ → ℝ, Tendsto (fun n ↦ f n 0) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ f n (1 / 2)) atTop (𝓝 0) ∧ ¬ TendstoUniformlyOn f 0 atTop (Icc 0 1) := by
  obtain ⟨f, -, hp, hu⟩ := Real.exists_continuous_tendsto_zero_not_tendstoUniformlyOn
  exact ⟨f, hp 0 ⟨le_rfl, zero_le_one⟩, hp (1 / 2) ⟨by norm_num, by norm_num⟩,
    fun h ↦ hu (h.mono Ioo_subset_Icc_self)⟩

-- Jiří Lebl, Basic Analysis I, v6.3, Exercise 6.2.8, p. 243, asks about L¹ norms under
-- uniform convergence to zero. Here Mathlib’s interval-integral theorem is applied to the
-- absolute values of the constant functions `1 / (n + 1)`.
example : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, |(fun _ : ℝ ↦ 1 / ((n : ℝ) + 1)) x|) atTop
    (𝓝 0) := by
  have hu : TendstoUniformlyOn (fun (n : ℕ) (_ : ℝ) ↦ 1 / ((n : ℝ) + 1)) 0 atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn x _
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact hn
  apply TendstoUniformlyOn.tendsto_intervalIntegral_nhds_zero
  rw [uIcc_of_le zero_le_one]
  change TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ |(fun _ : ℝ ↦ 1 / ((n : ℝ) + 1)) x|)
    (fun _ : ℝ ↦ (0 : ℝ)) atTop (Icc 0 1)
  simpa [Function.comp_def, Real.norm_eq_abs] using
    (uniformContinuous_norm.comp_tendstoUniformlyOn hu)
