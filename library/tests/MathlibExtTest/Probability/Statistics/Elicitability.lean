/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Elicitability

@[expose] public section

/-!
# Tests for elicitable functionals

* The squared loss elicits the mean of the Dirac measure at `3`: its expected score is minimized at
  `3` and only there.
* Under the Dirac measure at `0`, the expected pinball loss with `τ = 1/2` is minimized at the
  median `0` and not at `1`; under the equal mixture of the Dirac measures at `0` and `1`, both
  `1/2` and `1` minimize it, so the minimizers form a set, not one point.
* `t - y` is an oriented identification function for the mean on the probability measures with
  finite first moment.
* The squared loss is order sensitive for the constant functional `3` on the Dirac measure at `3`,
  hence strictly consistent for it.
* The probability measures with finite second moment are closed under mixtures, so, the mean
  being elicitable there, two of them with the same mean have mixtures with that mean.
-/

open MeasureTheory Set ProbabilityTheory ProbabilityTheory.Elicitation
open scoped ENNReal

namespace MathlibExtTest.Probability.Statistics.Elicitability

private theorem memLp_id_dirac (a : ℝ) (p : ℝ≥0∞) : MemLp (fun y : ℝ ↦ y) p (Measure.dirac a) :=
  (memLp_top_of_bound measurable_id.aestronglyMeasurable |a|
    ((ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).mpr
      le_rfl)).mono_exponent le_top

/-- The squared loss's expected score under the Dirac measure at `3` is minimized at `3`. -/
example : IsMinOn (expectedScore (Measure.dirac (3 : ℝ)) (fun t y ↦ (y - t) ^ 2)) univ 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, hmean⟩, -⟩ := (elicitableFunctionals ℝ).2
  have hP : Measure.dirac (3 : ℝ) ∈
      {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P} :=
    ⟨inferInstance, memLp_id_dirac 3 2⟩
  exact ((hmean _ hP 3).mpr (by simp)).2

/-- ... and at no other point. -/
example (t : ℝ)
    (h : IsMinOn (expectedScore (Measure.dirac (3 : ℝ)) (fun t y ↦ (y - t) ^ 2)) univ t) :
    t = 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, hmean⟩, -⟩ := (elicitableFunctionals ℝ).2
  have hP : Measure.dirac (3 : ℝ) ∈
      {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P} :=
    ⟨inferInstance, memLp_id_dirac 3 2⟩
  simpa using (hmean _ hP t).mp ⟨mem_univ _, h⟩

private theorem dirac_mem_firstMoment (a : ℝ) : Measure.dirac a ∈
    {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P} :=
  ⟨inferInstance, (memLp_id_dirac a 1).integrable le_rfl⟩

/-- Under the Dirac measure at `0`, the median `0` minimizes the expected pinball loss with
`τ = 1/2`. -/
example : IsMinOn (expectedScore (Measure.dirac (0 : ℝ))
    (fun t y ↦ 1 / 2 * (y - t)⁺ + (1 - 1 / 2) * (y - t)⁻)) univ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hquant⟩ := (elicitableFunctionals ℝ).2
  refine (((hquant (1 / 2) ⟨by norm_num, by norm_num⟩).2 _ (dirac_mem_firstMoment 0)).1 0).mpr
    ⟨?_, ?_⟩ <;> norm_num [measureReal_def]

/-- ... and `1` does not. -/
example : ¬ IsMinOn (expectedScore (Measure.dirac (0 : ℝ))
    (fun t y ↦ 1 / 2 * (y - t)⁺ + (1 - 1 / 2) * (y - t)⁻)) univ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hquant⟩ := (elicitableFunctionals ℝ).2
  rw [((hquant (1 / 2) ⟨by norm_num, by norm_num⟩).2 _ (dirac_mem_firstMoment 0)).1 1]
  rintro ⟨h, -⟩
  norm_num [measureReal_def] at h

-- The equal mixture of the Dirac measures at `0` and `1`.
private noncomputable def coin : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private theorem coin_mem : coin ∈
    {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P} := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  · exact (((memLp_id_dirac 0 1).integrable le_rfl).smul_measure (by simp)).add_measure
      (((memLp_id_dirac 1 1).integrable le_rfl).smul_measure (by simp))

private theorem dirac_eq_ofReal (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    Measure.dirac a s = ENNReal.ofReal (s.indicator 1 a) := by
  rw [Measure.dirac_apply' _ hs]
  by_cases h : a ∈ s <;> simp [h]

private theorem coin_real (s : Set ℝ) (hs : MeasurableSet s) :
    coin.real s = 1 / 2 * s.indicator 1 0 + 1 / 2 * s.indicator 1 1 := by
  have hn : ∀ a : ℝ, 0 ≤ s.indicator (1 : ℝ → ℝ) a := fun a ↦ indicator_nonneg (by simp) a
  rw [measureReal_def, coin, add_apply, smul_apply, smul_apply, dirac_eq_ofReal 0 hs,
    dirac_eq_ofReal 1 hs, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hn 0), ENNReal.toReal_ofReal (hn 1)]
  norm_num

/-- Under the equal mixture of the Dirac measures at `0` and `1`, both `1/2` and `1` minimize the
expected pinball loss with `τ = 1/2`: every median minimizes it. -/
example : IsMinOn (expectedScore coin
      (fun t y ↦ 1 / 2 * (y - t)⁺ + (1 - 1 / 2) * (y - t)⁻)) univ (1 / 2) ∧
    IsMinOn (expectedScore coin
      (fun t y ↦ 1 / 2 * (y - t)⁺ + (1 - 1 / 2) * (y - t)⁻)) univ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hquant⟩ := (elicitableFunctionals ℝ).2
  have h := ((hquant (1 / 2) ⟨by norm_num, by norm_num⟩).2 _ coin_mem).1
  refine ⟨(h _).mpr ⟨?_, ?_⟩, (h _).mpr ⟨?_, ?_⟩⟩ <;>
    simp [coin_real _ measurableSet_Iio, coin_real _ measurableSet_Iic, indicator_apply] <;>
    norm_num

/-- `t - y` is an oriented identification function for the mean on the probability measures
with finite first moment. -/
example : (elicitableFunctionals ℝ).1.isOrientedIdentificationFunction
    {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P} (fun P ↦ ∫ y, y ∂P)
    (fun t y ↦ t - y) := by
  rw [(elicitableFunctionals ℝ).2.2.2.2.2.2.2.1]
  refine ⟨∅, measure_empty, fun t _ P ⟨hprob, hP⟩ ↦ ?_⟩
  have hi : Integrable (fun y : ℝ ↦ t - y) P := (integrable_const t).sub hP
  have hint : ∫ y, t - y ∂P = t - ∫ y, y ∂P := by
    rw [integral_sub (integrable_const t) hP, integral_const]
    simp
  refine ⟨hi, ?_, ?_⟩ <;> rw [hint]
  · exact sub_eq_zero
  · exact sub_pos

/-- The squared loss is order sensitive for the constant functional `3` on the Dirac measure at
`3`, hence strictly consistent for it. -/
example : (elicitableFunctionals ℝ).1.isStrictlyConsistent {Measure.dirac 3} univ (fun _ ↦ 3)
    (fun t y ↦ (y - t) ^ 2) := by
  obtain ⟨-, -, -, hos, -, -, -, -, horder, -, -⟩ := (elicitableFunctionals ℝ).2
  refine horder _ _ _ _ (subset_univ _) ?_
  rw [hos]
  rintro P rfl t₁ - t₂ - h
  have hE : ∀ t : ℝ, expectedScore (Measure.dirac (3 : ℝ)) (fun t y ↦ (y - t) ^ 2) t =
      (((3 - t) ^ 2 : ℝ) : EReal) := by
    intro t
    have hm : Measurable (fun y : ℝ ↦ (y - t) ^ 2) := (measurable_id.sub_const t).pow_const 2
    have hi : Integrable (fun y : ℝ ↦ (y - t) ^ 2) (Measure.dirac (3 : ℝ)) :=
      integrable_dirac eNorm_lt_top
    have h := (hasExtendedLebesgueIntegral_of_integrable hm hi).2.2.symm
    rw [integral_dirac] at h
    exact h
  rw [hE, hE, EReal.coe_lt_coe_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

-- The probability measures with finite second moment.
private def secondMoment : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P}

private theorem secondMoment_mixture : ∀ P ∈ secondMoment, ∀ Q ∈ secondMoment, ∀ α : ℝ,
    0 ≤ α → α ≤ 1 → ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q ∈ secondMoment := by
  rintro P ⟨hP, hP2⟩ Q ⟨hQ, hQ2⟩ α h0 h1
  refine ⟨⟨?_⟩, (hP2.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hQ2.smul_measure ENNReal.ofReal_ne_top)⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- The mean is elicitable on the probability measures with finite second moment, which are
closed under mixtures, so a mixture of two of them with the same mean has that mean. -/
example (P Q : Measure ℝ) (hP : P ∈ secondMoment) (hQ : Q ∈ secondMoment)
    (h : ∫ y, y ∂P = ∫ y, y ∂Q) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∫ y, y ∂(ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q) = ∫ y, y ∂P := by
  obtain ⟨-, -, -, -, hel, -, -, -, -, ⟨hS, hcons⟩, -⟩ := (elicitableFunctionals ℝ).2
  have hT : (elicitableFunctionals ℝ).1.isElicitable secondMoment univ (fun P ↦ ∫ y, y ∂P) := by
    rw [hel]
    exact ⟨_, hS, hcons⟩
  exact (convex_levelSets_of_elicitable secondMoment_mixture hT).2 P hP Q hQ h α h0 h1

end MathlibExtTest.Probability.Statistics.Elicitability
