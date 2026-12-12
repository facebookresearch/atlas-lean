/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests for the hinge risk and the likelihood-ratio rule

The sample space is `Fin 2` with counting measure, with densities `f₀ = (3, 1)` and
`f₁ = (1, 2)`, weight `ω = 2` and margin `δ = 3`. The rule is `(0, 1)`: at the first point
`3 ≥ 2 · 1`, at the second `1 < 2 · 2`. The definitions are evaluated by unfolding: the rule at
both points, at a tie and at another weight, and the hinge risk of the rule (`9`), of the score
`(1/2, 2)` (`27/2`, where the hinge of the second point is cut at `0`) and of the constant
scores `1` (`12`) and `0` (`18`). The theorems then give the minimum `9 = 3 · (2 + 1)` and pin
down every nonnegative score of risk at most `9`.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk

/-- The rule flags the second point: `1 < 2 · 2`. -/
example : likelihoodRatioRule ![(3 : ℝ), 1] ![1, 2] 2 1 = 1 := by
  unfold likelihoodRatioRule
  norm_num

/-- The rule does not flag the first point: `3 ≥ 2 · 1`. -/
example : likelihoodRatioRule ![(3 : ℝ), 1] ![1, 2] 2 0 = 0 := by
  unfold likelihoodRatioRule
  norm_num

/-- A tie `2 = 2 · 1` is not flagged. -/
example : likelihoodRatioRule ![(2 : ℝ), 1] ![1, 2] 2 0 = 0 := by
  unfold likelihoodRatioRule
  norm_num

/-- The weight enters the rule: with `ω = 1/4` the second point is not flagged (`1 ≥ 1/2`). -/
example : likelihoodRatioRule ![(3 : ℝ), 1] ![1, 2] (1 / 4) 1 = 0 := by
  unfold likelihoodRatioRule
  norm_num

/-- The rule is not identically `0`. -/
example : likelihoodRatioRule ![(3 : ℝ), 1] ![1, 2] 2 1 ≠ 0 := by
  unfold likelihoodRatioRule
  norm_num

/-- The hinge risk of the rule, by unfolding: `3 · 1 · 1` from the first integral and
`2 · (max 0 3 · 1)` from the hinge at the first point, so `3 + 6 = 9`. -/
example : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3
    (likelihoodRatioRule ![3, 1] ![1, 2] 2) = 9 := by
  unfold hingeRisk likelihoodRatioRule
  simp only [integral_count, Fin.sum_univ_two]
  norm_num [max_def]

/-- The hinge risk of the score `(1/2, 2)`, by unfolding: `3 · (1/2) · 3 + 3 · 2 · 1 = 21/2`,
hinges `max 0 (3 - 3/2) · 1 = 3/2` and `max 0 (3 - 6) · 2 = 0`, so `21/2 + 2 · 3/2 = 27/2`. -/
example : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3 ![1 / 2, 2] = 27 / 2 := by
  unfold hingeRisk
  simp only [integral_count, Fin.sum_univ_two]
  norm_num [max_def]

/-- The constant score `1` pays the whole first integral, `3 · (3 + 1) = 12`. -/
example : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3 (fun _ => 1) = 12 := by
  unfold hingeRisk
  simp only [integral_count, Fin.sum_univ_two]
  norm_num [max_def]

/-- The constant score `0` pays the whole hinge, `2 · 3 · (1 + 2) = 18`. -/
example : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3 (fun _ => 0) = 18 := by
  unfold hingeRisk
  simp only [integral_count, Fin.sum_univ_two]
  norm_num [max_def]

/-- The hinge risk of the score `(1/2, 2)` is not `9`. -/
example : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3 ![1 / 2, 2] ≠ 9 := by
  unfold hingeRisk
  simp only [integral_count, Fin.sum_univ_two]
  norm_num [max_def]

/-- The risk formula of the rule: `3 · (min 3 2 + min 1 4) = 9`. -/
example : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3
    (likelihoodRatioRule ![3, 1] ![1, 2] 2) = 9 := by
  rw [hingeRisk_likelihoodRatioRule (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite Integrable.of_finite (by norm_num)]
  simp only [integral_count, Fin.sum_univ_two]
  norm_num

/-- Every nonnegative score has hinge risk at least `9`. -/
example (K : Fin 2 → ℝ) (hK : ∀ x, 0 ≤ K x) :
    9 ≤ hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3 K := by
  have h := hingeRisk_likelihoodRatioRule_le (ρ := Measure.count) (f₀ := ![(3 : ℝ), 1])
    (f₁ := ![1, 2]) (ω := 2) (δ := 3) (K := K) (measurable_of_finite _) (measurable_of_finite _)
    (ae_of_all _ fun x => by fin_cases x <;> norm_num) Integrable.of_finite Integrable.of_finite
    (by norm_num) (measurable_of_finite _).aemeasurable (ae_of_all _ hK) Integrable.of_finite
  rw [hingeRisk_likelihoodRatioRule (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite Integrable.of_finite (by norm_num)] at h
  simp only [integral_count, Fin.sum_univ_two] at h
  norm_num at h
  linarith

/-- A nonnegative score of risk at most `9` vanishes at the first point and is at least `1` at
the second. -/
example (K : Fin 2 → ℝ) (hK : ∀ x, 0 ≤ K x)
    (hle : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3 K ≤ 9) : K 0 = 0 ∧ 1 ≤ K 1 := by
  have hstar : hingeRisk Measure.count ![(3 : ℝ), 1] ![1, 2] 2 3
      (likelihoodRatioRule ![3, 1] ![1, 2] 2) = 9 := by
    rw [hingeRisk_likelihoodRatioRule (measurable_of_finite _) (measurable_of_finite _)
      Integrable.of_finite Integrable.of_finite (by norm_num)]
    simp only [integral_count, Fin.sum_univ_two]
    norm_num
  have h := ae_min_one_eq_likelihoodRatioRule (ρ := Measure.count) (f₀ := ![(3 : ℝ), 1])
    (f₁ := ![1, 2]) (ω := 2) (δ := 3) (K := K) (measurable_of_finite _) (measurable_of_finite _)
    (ae_of_all _ fun x => by fin_cases x <;> norm_num) Integrable.of_finite Integrable.of_finite
    (by norm_num) (measurable_of_finite _).aemeasurable (ae_of_all _ hK) Integrable.of_finite
    (hstar ▸ hle)
  rw [Measure.ae_count_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  unfold likelihoodRatioRule at h0 h1
  norm_num at h0 h1
  refine ⟨?_, ?_⟩
  · rcases min_choice (K 0) 1 with h' | h' <;> rw [h'] at h0
    · exact h0
    · norm_num at h0
  · exact h1

/-- The pointwise bound at `δ = 3`, `ω = 2`, `a = 3`, `b = 1` and `k = 1/2`:
`3 · min 3 2 = 6 ≤ 3 · (1/2) · 3 + 2 · (3/2) · 1 = 15/2`. -/
example : (3 : ℝ) * min 3 (2 * 1) ≤ 3 * (1 / 2) * 3 + 2 * (max 0 (3 - 3 * (1 / 2)) * 1) :=
  min_le_hingeIntegrand (by norm_num) (by norm_num) (by norm_num)
