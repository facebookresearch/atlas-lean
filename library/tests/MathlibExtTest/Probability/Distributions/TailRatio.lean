/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.TailRatio
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.CompetingExponentialClocks

/-! # Tail risk distinguishes the two orientations of one exponential law -/

open MeasureTheory ProbabilityTheory Filter Real Set
open WantedExt.Probability.TailRatio
open scoped Topology

private noncomputable abbrev P := expMeasure 1
private instance : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure one_pos
private lemma mem₂ : MemLp (id : ℝ → ℝ) 2 P :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_pow_expMeasure one_pos 2)
private lemma sd : √(variance id P) = 1 := by simp [P, variance_id_expMeasure one_pos]
private lemma mean : (∫ x, x ∂P) = 1 := by simpa using integral_id_expMeasure one_pos

-- The strict left tail of X vanishes at one standard deviation below its mean. Real.log 0
-- would be zero, so discarding the infinite-ratio convention would give the wrong diagnosis.
example :
    let d := tailRatio P id measurable_id mem₂ (by rw [sd]; norm_num)
    d.val.1 ⟨1, one_pos⟩ = ⊤ ∧ ¬ d.val.2 := by
  intro d
  have zero : P {x | id x < (∫ x, id x ∂P) - (1 : ℝ) * √(variance id P)} = 0 := by
    simp only [id_eq, mean, sd, mul_one, sub_self]
    apply measure_mono_null (show Iio (0 : ℝ) ⊆ Iic 0 from Iio_subset_Iic_self)
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]; norm_num
  refine ⟨(d.property.1 ⟨1, one_pos⟩).1 zero, ?_⟩
  intro hr; have hp := ((tailRisk_iff_subquadratic_log P id measurable_id mem₂
    (by rw [sd]; norm_num)).mp hr).1 ⟨1, one_pos⟩
  exact hp.ne' zero

-- Reflecting the same variable gives a strictly positive one-sided exponential tail and
-- does satisfy the asymptotic criterion, despite still having moments of every order.
example : (tailRatio P (-id) measurable_id.neg mem₂.neg
    (by rw [variance_neg, sd]; norm_num)).val.2 := by
  apply (tailRisk_iff_subquadratic_log P (-id) measurable_id.neg mem₂.neg
    (by rw [variance_neg, sd]; norm_num)).mpr
  let p := fun t : Ioi (0 : ℝ) ↦ P {ω | (-id : ℝ → ℝ) ω <
    (∫ x, (-id : ℝ → ℝ) x ∂P) - t.1 * √(variance (-id) P)}
  have hp (t : Ioi (0 : ℝ)) : (p t).toReal = exp (-(1 + t.1)) := by
    have eqs : {ω | (-id : ℝ → ℝ) ω < (∫ x, (-id : ℝ → ℝ) x ∂P) - t.1 * √(variance (-id) P)} =
        Ioi (1 + t.1) := by
      have hmean : (∫ x, (-id : ℝ → ℝ) x ∂P) = -1 := by
        change (∫ x : ℝ, -x ∂P) = -1; rw [integral_neg, mean]
      rw [variance_neg, sd, hmean]; ext x
      change -x < -1 - t.1 * 1 ↔ 1 + t.1 < x; constructor <;> intro hx <;> linarith
    change P.real _ = _
    rw [eqs, expMeasure_real_Ioi_of_nonneg one_pos (by linarith [show 0 < t.1 from t.property])]
    simp
  refine ⟨fun t ↦ ?_, ?_⟩
  · change 0 < p t; by_contra! h; have := hp t; rw [nonpos_iff_eq_zero.mp h] at this
    exact (exp_pos _).ne' this.symm
  · change Tendsto (fun t ↦ log (p t).toReal / t.1 ^ 2) atTop (𝓝 0)
    simp_rw [hp, log_exp]
    have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (show Tendsto (fun t : Ioi (0 : ℝ) ↦ t.1) atTop atTop from (map_val_Ioi_atTop 0).le)
    have e := ((hi.pow 2).add hi).neg
    simpa using e.congr (fun (t : Ioi (0 : ℝ)) ↦
      show -((t.1⁻¹) ^ 2 + t.1⁻¹) = -(1 + t.1) / t.1 ^ 2 by
      field_simp [show t.1 ≠ 0 from t.property.ne'])

-- A standard normal has positive left-tail probabilities at every threshold, but that alone
-- does not imply tail risk: its normalized log probabilities tend to -1/2 rather than zero.
example : ¬ (tailRatio (gaussianReal 0 1) id measurable_id (memLp_id_gaussianReal 2)
    (by simp [variance_id_gaussianReal])).val.2 := by
  intro hr
  have hz := ((tailRisk_iff_subquadratic_log _ id measurable_id (memLp_id_gaussianReal 2)
    (by simp [variance_id_gaussianReal])).mp hr).2
  have hN := tendsto_log_gaussian_tail_div_sq.comp
    (show Tendsto (fun t : Ioi (0 : ℝ) ↦ t.1) atTop atTop from (map_val_Ioi_atTop 0).le)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have e (t : Ioi (0 : ℝ)) :
      ((gaussianReal 0 1) {ω | id ω < (∫ x, id x ∂gaussianReal 0 1) -
        t.1 * √(variance id (gaussianReal 0 1))}).toReal = cdf (gaussianReal 0 1) (-t.1) := by
    simp only [variance_id_gaussianReal, NNReal.coe_one, sqrt_one, id_eq, integral_id_gaussianReal,
      zero_sub, mul_one, cdf_eq_real]; exact measureReal_congr Iio_ae_eq_Iic
  simp_rw [e] at hz
  have same := tendsto_nhds_unique hz hN
  norm_num at same
