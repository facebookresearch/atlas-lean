/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.TemperatureScaling
import Mathlib.Tactic

/-!
# Temperature scaling: tests

* Two copies of one example with the logits `(0, 1)`, labelled `1` with weight `3/4` and `0` with
  weight `1/4`: the best inverse temperature is `log 3`, where the confidence of the class `1` is
  `3/4`, and it is positive, as the mean logit `3/4` of the labels exceeds the average logit `1/2`.
* With the logits `(0, 1)` and `β = 2`, the class `1` is still the more likely one.
* In the example of the module, the excess loss of `β = 0` over `β = log 2` is the mean relative
  entropy.
-/

namespace CSLibExtTest.MachineLearning.TemperatureScalingTests

open Real Cslib.MachineLearning.TemperatureScaling

-- The weights `3/4` and `1/4`.
private noncomputable def w : Fin 2 → ℝ := ![3 / 4, 1 / 4]

-- The logits `(0, 1)` for both examples.
private noncomputable def z : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![0, 1]

-- The labels `1` and `0`.
private def y : Fin 2 → Fin 2 := ![1, 0]

-- The confidences at `β = log 3`.
private theorem hp (i : Fin 2) :
    tempProb z (log 3) i 1 = 3 / 4 ∧ tempProb z (log 3) i 0 = 1 / 4 := by
  have e : exp (log 3) = 3 := exp_log (by norm_num)
  simp [tempProb, softmax, z, Fin.sum_univ_two, e]
  norm_num

example : IsMinOn (tempLoss w z y) Set.univ (log 3) ∧
    ∀ β, IsMinOn (tempLoss w z y) Set.univ β → β = log 3 := by
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have h := isMinOn_tempLoss_iff hw z y
  have hmin : IsMinOn (tempLoss w z y) Set.univ (log 3) := (h.1 _).2 (by
    simp only [Fin.sum_univ_two, (hp _).1, (hp _).2]
    norm_num [w, z, y])
  obtain ⟨β₀, -, huniq⟩ := h.2.1 ⟨1, by norm_num [w], 1, by norm_num [z, y]⟩
    ⟨0, by norm_num [w], 0, by norm_num [z, y]⟩
  exact ⟨hmin, fun β hβ ↦ (huniq β hβ).trans (huniq _ hmin).symm⟩

example : 0 < log 3 ↔ ∑ i, w i * ((∑ k, z i k) / Fintype.card (Fin 2)) <
    ∑ i, w i * z i (y i) := by
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have h := isMinOn_tempLoss_iff hw z y
  have hmin : IsMinOn (tempLoss w z y) Set.univ (log 3) := (h.1 _).2 (by
    simp only [Fin.sum_univ_two, (hp _).1, (hp _).2]
    norm_num [w, z, y])
  exact h.2.2.1 ⟨0, by norm_num [w], 0, 1, by norm_num [z]⟩ _ hmin

example : tempProb z 2 0 0 ≤ tempProb z 2 0 1 :=
  (tempProb_le_tempProb_iff z two_pos 0 0 1).2 (by
    simp only [tempProb, softmax, z, Fin.sum_univ_two]
    norm_num
    rw [inv_eq_one_div, div_le_div_iff_of_pos_right (by positivity)]
    exact one_le_exp zero_le_one)

example : tempLoss exampleWeights exampleLogits exampleLabels 0 -
    tempLoss exampleWeights exampleLogits exampleLabels (log 2) =
      ∑ i, exampleWeights i * ∑ k, tempProb exampleLogits (log 2) i k *
        log (tempProb exampleLogits (log 2) i k / tempProb exampleLogits 0 i k) := by
  have hw : ∀ i, 0 ≤ exampleWeights i := fun i ↦ by fin_cases i <;> norm_num [exampleWeights]
  have hmin := isMinOn_tempLoss_example.1
  have hfoc := ((isMinOn_tempLoss_iff hw exampleLogits exampleLabels).1 (log 2)).1 hmin
  exact (tempLoss_excess_eq exampleWeights exampleLogits exampleLabels (log 2) 0).2 hfoc

end CSLibExtTest.MachineLearning.TemperatureScalingTests
