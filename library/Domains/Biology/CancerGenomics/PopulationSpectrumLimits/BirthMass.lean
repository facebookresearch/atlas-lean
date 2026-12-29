/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Coordinates
import Domains.Biology.CancerGenomics.DriftDivisionThreshold

/-!
# Discounting the offspring of one individual

A finite third moment supplies the square integrability used for the centering
error. The exponential transform of the birth time of the children gives the
factor for iterating the estimates by generation.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {u : PMF ℕ} {a q : ℝ}

/-- A finite third offspring moment implies square integrability of the count,
by `integrable_sum_dirac_iff` for its discrete law. -/
public theorem offspring_memLp (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  rw [← Measure.sum_smul_dirac u.toMeasure, integrable_sum_dirac_iff
    (fun _ ↦ measure_ne_top _ _)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h3
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  cases k with
  | zero => norm_num
  | succ k => exact pow_le_pow_right₀ (by simp) (by decide)

/-- For a square integrable offspring count, the integral is exactly the series
`offspringMean`, by `integral_countable`. -/
public theorem offspring_integral (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    (∫ k : ℕ, (k : ℝ) ∂u.toMeasure) = offspringMean u := by
  rw [integral_countable (hk.integrable (by norm_num)), offspringMean]
  exact tsum_congr fun k ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      smul_eq_mul, mul_comm]

/-- For positive lifetime rate, the root lifetime and count have the product of the
exponential and offspring laws, by projecting `split_preserves`. -/
public theorem reproduction_preserves (ha : 0 < a) (u : PMF ℕ) :
    MeasurePreserving (fun ω : Noise ↦ (lifetime a ω [], offspring ω []))
      (noiseLaw u) ((expMeasure a).prod u.toMeasure) := by
  let := isProbabilityMeasure_expMeasure ha
  exact measurePreserving_fst.comp (split_preserves ha u)

/-- The root count has finite second moment under the tree law whenever the
offspring distribution has finite second moment and the lifetime rate is positive. -/
public theorem count_memLp (ha : 0 < a) (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    MemLp (fun ω : Noise ↦ (offspring ω [] : ℝ)) 2 (noiseLaw u) := by
  let := isProbabilityMeasure_expMeasure ha
  exact hk.comp_measurePreserving (measurePreserving_snd.comp (reproduction_preserves ha u))

/-- At positive rate and with square integrable offspring count, its product with
a measurable function of the lifetime has the product integral. -/
public theorem reproduction_integral (ha : 0 < a)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, (offspring ω [] : ℝ) * f (lifetime a ω []) ∂noiseLaw u) =
      offspringMean u * ∫ x, f x ∂expMeasure a := by
  let := isProbabilityMeasure_expMeasure ha
  have he := (reproduction_preserves ha u).hasLaw.integral_comp
    (f := fun p : ℝ × ℕ ↦ f p.1 * (p.2 : ℝ)) (by apply Measurable.aestronglyMeasurable; fun_prop)
  rw [integral_prod_mul f (fun k : ℕ ↦ (k : ℝ)), offspring_integral hk, mul_comm] at he
  exact (integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)).trans he

/-- The factor `a / (a + q) * offspringMean u`. For `a > 0`, `q ≥ 0`, and a
square-integrable offspring count under `u`, `child_discount` identifies this
factor with the expected total discount of the children. -/
@[expose] public def ratio (a q : ℝ) (u : PMF ℕ) := a / (a + q) * offspringMean u

/-- A discount strictly larger than the positive growth rate gives a nonnegative
ratio strictly below one when the lifetime rate is positive and the mean exceeds one. -/
public theorem ratio_bounds (ha : 0 < a) (hm : 1 < offspringMean u)
    (hq : growthRate a u < q) : 0 ≤ ratio a q u ∧ ratio a q u < 1 := by
  unfold growthRate at hq
  have hp : 0 < q := (mul_pos ha (sub_pos.mpr hm)).trans hq
  have h₀ : 0 < offspringMean u := one_pos.trans hm
  unfold ratio
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

/-- For positive lifetime rate, nonnegative discount and square integrable
offspring count, the child count times the lifetime discount is integrable under
the product law and has integral `ratio`. The Laplace transform is
`DriftDivisionThreshold.extinctionThreshold_expMeasure`. -/
public theorem child_discount (ha : 0 < a) (hq : 0 ≤ q)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    Integrable (fun p : ℝ × ℕ ↦ exp (-(q * p.1)) * (p.2 : ℝ))
      ((expMeasure a).prod u.toMeasure) ∧
    (∫ p : ℝ × ℕ, exp (-(q * p.1)) * (p.2 : ℝ) ∂(expMeasure a).prod u.toMeasure) =
      ratio a q u := by
  let := isProbabilityMeasure_expMeasure ha
  have hx : ∀ᵐ x ∂expMeasure a, 0 < x := by
    rw [ae_iff]
    simpa [Set.Iic_def, expMeasure] using DriftDivisionThreshold.gammaMeasure_Iic_zero 1 a
  have hi : Integrable (fun x ↦ exp (-(q * x))) (expMeasure a) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hx] with x h
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hq h.le)
  refine ⟨hi.mul_prod (hk.integrable (by norm_num)), ?_⟩
  rw [integral_prod_mul (fun x ↦ exp (-(q * x))) (fun k : ℕ ↦ (k : ℝ)), offspring_integral hk]
  exact congrArg (· * offspringMean u)
    ((DriftDivisionThreshold.extinctionThreshold_expMeasure ha).1 q hq)

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
