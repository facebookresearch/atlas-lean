/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingComparison
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

open MeasureTheory ProbabilityTheory Set Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonSamplingComparison

-- The reference arm draws either 0 or 1 while the competing arm draws the threshold itself.
-- This exercises the closed threshold on the competing arm, including equality at the cutoff.
noncomputable def twoArmLaws (p : unitInterval) (j : Fin 2) : Measure ℝ :=
  if j = 0 then bernoulliMeasure 1 0 p else Measure.dirac (1 / 2)

instance instIsProbabilityMeasureTwoArmLaws (p : unitInterval) (j : Fin 2) :
    IsProbabilityMeasure (twoArmLaws p j) := by
  unfold twoArmLaws
  split <;> infer_instance

theorem bernoulli_reference_comparison (p : unitInterval) :
    (unitInterval.toNNReal p : ℝ≥0∞) * Measure.pi (twoArmLaws p)
      {q | (∀ j, j ≠ 1 → q j < q 1) ∧ q 1 ≤ 1 / 2} ≤
    (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) * Measure.pi (twoArmLaws p)
      {q | (∀ j, j ≠ 0 → q j < q 0) ∧ q 1 ≤ 1 / 2} := by
  have H := thompson_threshold_play_comparison (twoArmLaws p) (i := 1) (b := 0) (by decide) (1 / 2)
  simpa only [twoArmLaws, ↓reduceIte, bernoulliMeasure_apply p measurableSet_Ioi,
    bernoulliMeasure_apply p measurableSet_Iic, mem_Ioi, mem_Iic,
    show (1 / 2 : ℝ) < 1 by norm_num, show ¬ (1 / 2 : ℝ) < 0 by norm_num,
    show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, show (0 : ℝ) ≤ 1 / 2 by norm_num] using H

private theorem dirac_coordinate (μ : Fin 2 → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (j : Fin 2) (x : ℝ) (hj : μ j = Measure.dirac x) : ∀ᵐ q ∂Measure.pi μ, q j = x := by
  rw [ae_iff]
  change Measure.pi μ (Function.eval j ⁻¹' ({x}ᶜ : Set ℝ)) = 0
  rw [(measurePreserving_eval μ j).measure_preimage
    (measurableSet_singleton x).compl.nullMeasurableSet, hj]
  simp

-- Both sides are p(1 − p), including at the two endpoint probabilities.
example (p : unitInterval) :
    let a : ℝ≥0∞ := unitInterval.toNNReal p
    let b : ℝ≥0∞ := unitInterval.toNNReal (unitInterval.symm p)
    (a * Measure.pi (twoArmLaws p) {q | (∀ j, j ≠ 1 → q j < q 1) ∧ q 1 ≤ 1 / 2} = a * b) ∧
      (b * Measure.pi (twoArmLaws p) {q | (∀ j, j ≠ 0 → q j < q 0) ∧ q 1 ≤ 1 / 2} = a * b) := by
  have h₁ := dirac_coordinate (twoArmLaws p) 1 (1 / 2) (by simp [twoArmLaws])
  have hL : Measure.pi (twoArmLaws p) {q | (∀ j, j ≠ 1 → q j < q 1) ∧ q 1 ≤ 1 / 2} =
      twoArmLaws p 0 (Iio (1 / 2)) := by
    rw [← (measurePreserving_eval (twoArmLaws p) 0).measure_preimage
      measurableSet_Iio.nullMeasurableSet]
    apply measure_congr
    filter_upwards [h₁] with q hq
    simp [Fin.forall_fin_two, hq, Function.eval]
  have hR : Measure.pi (twoArmLaws p) {q | (∀ j, j ≠ 0 → q j < q 0) ∧ q 1 ≤ 1 / 2} =
      twoArmLaws p 0 (Ioi (1 / 2)) := by
    rw [← (measurePreserving_eval (twoArmLaws p) 0).measure_preimage
      measurableSet_Ioi.nullMeasurableSet]
    apply measure_congr
    filter_upwards [h₁] with q hq
    simp [Fin.forall_fin_two, hq, Function.eval]
  dsimp only
  rw [hL, hR]
  norm_num [twoArmLaws, bernoulliMeasure_apply p measurableSet_Iio,
    bernoulliMeasure_apply p measurableSet_Ioi, mul_comm]

-- When both scores equal the threshold, neither arm is a strict winner.
example (y : ℝ) :
    let P := Measure.pi (fun _ : Fin 2 ↦ Measure.dirac y)
    P {q | (∀ j, j ≠ 1 → q j < q 1) ∧ q 1 ≤ y} = 0 ∧
      P {q | (∀ j, j ≠ 0 → q j < q 0) ∧ q 1 ≤ y} = 0 := by
  have h₀ := dirac_coordinate (fun _ : Fin 2 ↦ Measure.dirac y) 0 y rfl
  have h₁ := dirac_coordinate (fun _ : Fin 2 ↦ Measure.dirac y) 1 y rfl
  constructor <;> apply measure_mono_null (t := {q : Fin 2 → ℝ | ¬(q 0 = y ∧ q 1 = y)})
  · intro q h he
    exact (not_lt_of_ge (le_of_eq (he.2.trans he.1.symm))) (h.1 0 (by decide))
  · exact ae_iff.mp (h₀.and h₁)
  · intro q h he
    exact (not_lt_of_ge (le_of_eq (he.1.trans he.2.symm))) (h.1 1 (by decide))
  · exact ae_iff.mp (h₀.and h₁)

end CSLibExtTest.MachineLearning.Bandit.ThompsonSamplingComparison
