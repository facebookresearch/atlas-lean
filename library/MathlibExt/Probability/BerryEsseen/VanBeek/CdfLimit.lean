/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.PeriodMass
public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a distribution function at every point

The centered indicator of `(-∞,x]` is a limit of rescaled sawtooths.
At equality the sawtooth is always `1/2`, so no continuity assumption
on the distribution function is needed. Reflection gives a one-sided
inequality, sufficient for the opposite sign of the discrepancy.
-/

public section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

private theorem tendsto_saw {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) (x z : ℝ) :
    Tendsto (fun n => saw ((z - x) / H n)) atTop
      (𝓝 ((Iic x).indicator (fun _ => (1 : ℝ)) z - 1 / 2)) := by
  have ht : Tendsto (fun n => (z - x) / H n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hH
  by_cases hz : z ≤ x
  · rw [indicator_of_mem (mem_Iic.mpr hz)]
    have h : 1 - 1 / (2 : ℝ) = 1 / 2 - -0 := by norm_num
    rw [h]
    refine (tendsto_const_nhds.sub ht.neg).congr' ?_
    filter_upwards [hH.eventually (eventually_gt_atTop 0),
      ht.neg.eventually (gt_mem_nhds (show -(0 : ℝ) < 1 by norm_num))] with n hn hn'
    have hx : 0 ≤ -((z - x) / H n) :=
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hn.le)
    rw [saw, Int.fract_eq_self.mpr ⟨hx, hn'⟩]
  rw [indicator_of_notMem (show z ∉ Iic x from hz)]
  refine (ht.sub tendsto_const_nhds).congr' ?_
  filter_upwards [hH.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  have hp := div_pos (sub_pos.mpr (lt_of_not_ge hz)) hn
  have hf := Int.fract_eq_self.mpr ⟨hp.le, hn'⟩
  rw [saw_eq (hf.trans_ne hp.ne'), hf]

/-- For any real probability law and periods tending to positive
infinity, the sawtooth expectations at a fixed shift `x` tend to
the cdf at `x` minus one half, even at an atom. This uses
`tendsto_integral_of_dominated_convergence` and `cdf_eq_real`. -/
theorem tendsto_saw_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) (x : ℝ) :
    Tendsto (fun n => ∫ z, saw ((z - x) / H n) ∂μ) atTop (𝓝 (cdf μ x - 1 / 2)) := by
  have he : cdf μ x - 1 / 2 =
      ∫ z, (Iic x).indicator (fun _ => (1 : ℝ)) z - 1 / 2 ∂μ := by
    rw [integral_sub ((integrable_const _).indicator measurableSet_Iic) (integrable_const _),
      integral_indicator measurableSet_Iic, setIntegral_const, integral_const, probReal_univ,
      one_smul, smul_eq_mul, mul_one, cdf_eq_real]
  rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1 / 2) ?_ (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => norm_saw_le _)
    (Eventually.of_forall (tendsto_saw hH x))
  exact fun _ => (measurable_saw.comp (by fun_prop)).aestronglyMeasurable

/-- For any probability law the discrepancy of its cdf below the
standard Gaussian cdf at `x` is at most the opposite discrepancy for
the reflected law at `-x`. The possible atom at `x` is included on
both sides of the reflection, using `cdf_gaussianReal_neg`. -/
theorem reflect_cdf_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (gaussianReal 0 1) x - cdf μ x ≤
      cdf (μ.map (fun y => -y)) (-x) - cdf (gaussianReal 0 1) (-x) := by
  have hm : Measurable (fun y : ℝ => -y) := measurable_neg
  have he : (fun y : ℝ => -y) ⁻¹' Iic (-x) = (Iio x)ᶜ := by ext; simp
  rw [cdf_gaussianReal_neg, cdf_eq_real μ, cdf_eq_real (μ.map _),
    map_measureReal_apply hm measurableSet_Iic, he, measureReal_compl measurableSet_Iio,
    probReal_univ]
  linarith [measureReal_mono (μ := μ) (Iio_subset_Iic_self (a := x))]

end BerryEsseen.VanBeek
