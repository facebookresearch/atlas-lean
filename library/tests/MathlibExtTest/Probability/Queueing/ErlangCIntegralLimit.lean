/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.ErlangCIntegralLimit
import MathlibExt.Probability.Distributions.GaussianCdf

/-! # Integer square loads and the inverse Erlang C integral -/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

-- For load n² and n²+n servers the integrand has an ordinary natural-number power.
-- The delay expression is the reciprocal of the integral, not the integral itself.
example :
    let p := (1 + BerryEsseenModel.normalCDF 1 / gaussianPDFReal 0 1 1)⁻¹
    p ∈ Ioo 0 1 ∧ Tendsto (fun n : ℕ ↦
      (∫ x in Ioi (0 : ℝ), (n : ℝ) ^ 2 * x * (1 + x) ^ (n ^ 2 + n - 1) *
        exp (-((n : ℝ) ^ 2 * x)))⁻¹) atTop (𝓝 p) := by
  intro p
  have hΦ : 0 < BerryEsseenModel.normalCDF 1 := (cdf_nonneg _ 0).trans_lt
    (strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num : (0 : ℝ) < 1))
  have hr := div_pos hΦ (gaussianPDFReal_pos 0 1 1 one_ne_zero)
  have hden : 1 < 1 + BerryEsseenModel.normalCDF 1 / gaussianPDFReal 0 1 1 := by linarith
  refine ⟨⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hden⟩, ?_⟩
  have hload : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h := (erlangC_integral_limit zero_lt_one).comp hload
  simp only [Function.comp_def, sqrt_sq (Nat.cast_nonneg _), one_mul] at h
  apply (h.inv₀ (by linarith)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [← Real.rpow_natCast (1 + _) (n ^ 2 + n - 1), Nat.cast_sub (by omega : 1 ≤ n ^ 2 + n),
    Nat.cast_add, Nat.cast_pow, Nat.cast_one]
