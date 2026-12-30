/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.RangeRSIRCriticalProbability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the lower bound on the critical probability of range-`R` SIR epidemics

The increments are realized as the coordinates of a countable product of uniform laws on the cube
`[-1,1]^d`. The tests instantiate
`WantedExt.Biology.RangeRSIRCriticalProbabilityWanted.critical_probability_lower_bound` in each
of the dimensions four, five and six: the explicit constant `2/5 < 9/(2π²)` with the logarithmic
factor in dimension four, summability and the constants `1/40` and `1/80` in dimensions five and
six, and the liminf statement in dimensions four and five. A corollary is that `p_c(R)` strictly
exceeds the mean-field value `1/V(R)` for all large ranges.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.RangeRSIRCriticalProbability

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.RangeRSIRCriticalProbabilityWanted

/-- The uniform law on the cube `[-1,1]^d`. -/
noncomputable def cubeLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  ProbabilityTheory.cond volume (Set.Icc (-1) 1)

instance instIsProbabilityMeasureCubeLaw (d : ℕ) : IsProbabilityMeasure (cubeLaw d) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [Real.volume_Icc_pi] <;> simp

/-- The law of independent uniform increments. -/
noncomputable def stepLaw (d : ℕ) : Measure (ℕ → Fin d → ℝ) :=
  Measure.infinitePi fun _ => cubeLaw d

instance instIsProbabilityMeasureStepLaw (d : ℕ) : IsProbabilityMeasure (stepLaw d) := by
  unfold stepLaw; infer_instance

/-- The increments: the coordinates of the product space. -/
def step (d : ℕ) (j : ℕ) (ω : ℕ → Fin d → ℝ) : Fin d → ℝ := ω j

theorem step_uniform (d j : ℕ) :
    pdf.IsUniform (step d j) (Set.Icc (-1 : Fin d → ℝ) 1) (stepLaw d) volume := by
  rw [pdf.IsUniform, stepLaw]
  exact ⟨(measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => cubeLaw d) j).map_eq⟩

theorem step_indep (d : ℕ) : iIndepFun (step d) (stepLaw d) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => cubeLaw d) (X := fun _ x => x) fun _ => measurable_id

/-- One uniform increment stays in the cube, so the first collision term is one. -/
theorem collisionTerm_zero (d : ℕ) : collisionTerm (stepLaw d) (step d) 0 = 1 := by
  have h1 : (stepLaw d) (step d 0 ⁻¹' Set.Icc (-1) 1) = 1 := by
    rw [(step_uniform d 0).measure_preimage measurableSet_Icc, Set.inter_self,
      ENNReal.div_self] <;> rw [Real.volume_Icc_pi] <;> simp
  have h2 : {ω | (∑ j ∈ Finset.range 1, step d j ω) ∈ Set.Icc (-1 : Fin d → ℝ) 1} =
      step d 0 ⁻¹' Set.Icc (-1) 1 := by ext ω; simp
  rw [collisionTerm, returnProbability, h2, measureReal_def, h1]
  norm_num

/-- Summability in dimensions five and six bounds the constant below by its first term. -/
theorem inv_two_pow_le_collisionConstant {d : ℕ} (hd4 : 4 ≤ d) (hd6 : d ≤ 6) (hd : d ≠ 4) :
    ((2 : ℝ) ^ d)⁻¹ ≤ collisionConstant d (stepLaw d) (step d) := by
  have hs := (critical_probability_lower_bound d hd4 hd6 (stepLaw d) (step d) (step_uniform d)
    (step_indep d)).1 hd
  have h1 := hs.le_tsum 0 fun k _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  rw [collisionTerm_zero] at h1
  rw [collisionConstant, ite_eq_right hd]
  exact le_mul_of_one_le_right (by positivity) h1

theorem two_fifths_lt : (2 / 5 : ℝ) < collisionConstant 4 (stepLaw 4) (step 4) := by
  rw [collisionConstant, ite_eq_left rfl, lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Dimension four: the correction is at least `(2/5) log R / R⁴` for all large `R`. -/
theorem four_dimensional : ∃ c : ℝ, 0 < c ∧ ∀ R : ℤ, c < (R : ℝ) →
    2 / 5 * Real.log (R : ℝ) / (R : ℝ) ^ 4 ≤ criticalCorrection 4 R := by
  simpa using (critical_probability_lower_bound 4 le_rfl (by norm_num) (stepLaw 4) (step 4)
    (step_uniform 4) (step_indep 4)).2.1 (2 / 5) two_fifths_lt

/-- Dimension five: the correction is at least `1 / (40 R⁵)` for all large `R`. -/
theorem five_dimensional : ∃ c : ℝ, 0 < c ∧ ∀ R : ℤ, c < (R : ℝ) →
    1 / 40 / (R : ℝ) ^ 5 ≤ criticalCorrection 5 R := by
  have h := inv_two_pow_le_collisionConstant (d := 5) (by norm_num) (by norm_num) (by norm_num)
  simpa using (critical_probability_lower_bound 5 (by norm_num) (by norm_num) (stepLaw 5) (step 5)
    (step_uniform 5) (step_indep 5)).2.1 (1 / 40) (lt_of_lt_of_le (by norm_num) h)

/-- Dimension six: the correction is at least `1 / (80 R⁶)` for all large `R`. -/
theorem six_dimensional : ∃ c : ℝ, 0 < c ∧ ∀ R : ℤ, c < (R : ℝ) →
    1 / 80 / (R : ℝ) ^ 6 ≤ criticalCorrection 6 R := by
  have h := inv_two_pow_le_collisionConstant (d := 6) (by norm_num) (by norm_num) (by norm_num)
  simpa using (critical_probability_lower_bound 6 (by norm_num) (by norm_num) (stepLaw 6) (step 6)
    (step_uniform 6) (step_indep 6)).2.1 (1 / 80) (lt_of_lt_of_le (by norm_num) h)

/-- For large ranges in dimension four the critical probability exceeds the mean-field value. -/
theorem mean_field_lt_criticalProb : ∃ c : ℝ, ∀ R : ℤ, c < (R : ℝ) →
    1 / ((2 * (R : ℝ) + 1) ^ 4 - 1) <
      MathlibExt.Probability.ProductBondPercolation.criticalProb (rangeGraph 4 R) := by
  obtain ⟨c, hc, h⟩ := four_dimensional
  refine ⟨max c 1, fun R hR => ?_⟩
  obtain ⟨hcR, hR1⟩ := max_lt_iff.mp hR
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos hR1
  have hV : (0 : ℝ) < (2 * (R : ℝ) + 1) ^ 4 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith) (by norm_num))
  have h1 : (0 : ℝ) < 2 / 5 * Real.log (R : ℝ) / (R : ℝ) ^ 4 := by positivity
  have h2 := h1.trans_le (h R hcR)
  rw [criticalCorrection] at h2
  rw [div_lt_iff₀ hV]
  linarith

/-- The liminf form in dimension four, with the explicit constant `9/(2π²)`. -/
example : ((9 / (2 * Real.pi ^ 2) : ℝ) : EReal) ≤ liminf (fun R : ℤ =>
    (criticalCorrection 4 R * (R : ℝ) ^ 4 / Real.log (R : ℝ) : EReal)) atTop := by
  simpa [collisionConstant] using (critical_probability_lower_bound 4 le_rfl (by norm_num)
    (stepLaw 4) (step 4) (step_uniform 4) (step_indep 4)).2.2

/-- The liminf form in dimension five, bounded below by the first term of the series. -/
example : ((1 / 32 : ℝ) : EReal) ≤ liminf (fun R : ℤ =>
    (criticalCorrection 5 R * (R : ℝ) ^ 5 : EReal)) atTop := by
  have h := inv_two_pow_le_collisionConstant (d := 5) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (le_trans (by norm_num) h)) ?_
  simpa using (critical_probability_lower_bound 5 (by norm_num) (by norm_num) (stepLaw 5) (step 5)
    (step_uniform 5) (step_indep 5)).2.2

end DomainsTest.Biology.Epidemiology.RangeRSIRCriticalProbability
