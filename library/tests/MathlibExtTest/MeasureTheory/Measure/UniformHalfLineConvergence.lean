/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.UniformHalfLineConvergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

open Set Filter MeasureTheory ProbabilityTheory MathlibExt.HalfLineConvergence
open scoped Topology

-- If the lower median of `μ` is also a median of `ν`, the CDFs of `μ` and `ν` differ by at most 1/2
-- at every point.
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : let q := cdfQuantile μ (1/2); 1/2 ≤ cdf ν q ∧ ν.real (Iio q) ≤ 1/2) (x : ℝ) :
    |cdf ν x - cdf μ x| ≤ 1/2 := by
  have H := cdf_error_le_of_quantile_grid μ ν (N := 2) (by decide) (e := 0) le_rfl
    (fun j hj hj' ↦ by
      have hj1 : j = 1 := by omega
      subst j
      simpa using h) x
  simpa [cdf_eq_real] using H

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.9, p. 233: for CDFs on [0,1],
-- nonnegativity supplies the lower bound and the right-endpoint value bounds the entire interval.
example (ν : ℕ → Measure ℝ) (h : Tendsto (fun n ↦ cdf (ν n) 1) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n x ↦ cdf (ν n) x) 0 atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr; intro ε hε
  filter_upwards [h.eventually_lt_const hε] with n hn x hx
  simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg _ _)]
    using ((monotone_cdf (ν n) hx.2).trans_lt hn)

-- If both ray masses eventually equal those of a unit atom, its discontinuity poses no obstacle.
example (ν : ℕ → ProbabilityMeasure ℝ) (h : ∀ x : ℝ, ∀ᶠ n in atTop,
    (ν n : Measure ℝ).real (Iio x) = (Measure.dirac 0).real (Iio x) ∧
    (ν n : Measure ℝ).real (Iic x) = (Measure.dirac 0).real (Iic x)) :
    TendstoUniformly (fun n x ↦ cdf (ν n) x) (cdf (Measure.dirac 0)) atTop := by
  apply (uniform_cdf_iff_ray_limits _ _).mpr; intro x
  exact ⟨tendsto_const_nhds.congr' ((h x).mono fun _ hx ↦ hx.1.symm),
    tendsto_const_nhds.congr' ((h x).mono fun _ hx ↦ hx.2.symm)⟩

-- For an atomless weak limit, CDFs converge uniformly and open-ray masses converge at every x.
example {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    [NullSingletonClass (μ : Measure ℝ)] (hw : Tendsto ν atTop (𝓝 μ)) :
    TendstoUniformly (fun n x ↦ cdf (ν n) x) (cdf μ) atTop ∧
      ∀ x : ℝ, Tendsto (fun n ↦ (ν n : Measure ℝ).real (Iio x)) atTop
        (𝓝 (μ.toMeasure.real (Iio x))) := by
  have U := (uniform_cdf_iff_atom_limits_of_weak hw).mpr (fun x hx ↦ by
    simp [measureReal_def] at hx)
  exact ⟨U, fun x ↦ ((uniform_cdf_iff_ray_limits _ _).mp U x).1⟩

-- Atoms approaching zero from the left give weak and pointwise CDF convergence, but not uniform
-- convergence: the approximating laws put zero mass at the limit atom itself.
example : let ν (n : ℕ) := diracProba (-(1 / ((n : ℝ) + 1)))
    Tendsto ν atTop (𝓝 (diracProba (0 : ℝ))) ∧
      (∀ x : ℝ, Tendsto (fun n ↦ cdf (ν n) x) atTop (𝓝 (cdf (diracProba (0 : ℝ)) x))) ∧
      ¬TendstoUniformly (fun n x ↦ cdf (ν n) x) (cdf (diracProba (0 : ℝ))) atTop := by
  let a (n : ℕ) := -(1 / ((n : ℝ) + 1))
  have neg (n : ℕ) : a n < 0 := neg_lt_zero.mpr (by positivity : 0 < 1 / ((n : ℝ) + 1))
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hw := (continuous_diracProba.tendsto (0 : ℝ)).comp ha
  refine ⟨hw, fun x ↦ ?_, fun U ↦ ?_⟩
  · apply tendsto_const_nhds.congr'
    by_cases hx : 0 ≤ x
    · exact .of_forall fun n ↦ by
        change cdf (diracProba (0 : ℝ)) x = cdf (diracProba (a n)) x
        simp [cdf_eq_real, diracProba, hx, (neg n).le.trans hx]
    · filter_upwards [ha.eventually_const_lt (lt_of_not_ge hx)] with n hn
      change cdf (diracProba (0 : ℝ)) x = cdf (diracProba (a n)) x
      simp [cdf_eq_real, diracProba, Measure.dirac_real_apply, hx, hn.not_ge]
  · have A := (uniform_cdf_iff_atom_limits_of_weak hw).mp U 0
      (by simp [diracProba])
    have z (n : ℕ) : ((diracProba (a n)).toMeasure.real {0}) = 0 := by
      simp [diracProba, Measure.dirac_real_apply, (neg n).ne]
    have o : ((diracProba (0 : ℝ)).toMeasure.real {0}) = 1 := by
      simp [diracProba]
    change Tendsto (fun n ↦ (diracProba (a n)).toMeasure.real {0}) atTop _ at A
    simp only [z, o] at A
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds A)
