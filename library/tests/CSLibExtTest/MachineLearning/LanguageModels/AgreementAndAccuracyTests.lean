/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.AgreementAndAccuracy
import Mathlib.Tactic

/-!
# Tests for agreement and accuracy

* `calibrated_together`: two questions of weight `1/2`, answered with the probabilities
  `1/2, 3/10, 1/5`; the first question is right too often (`3/5, 2/5, 3/10`) and the second too
  rarely (`2/5, 1/5, 1/10`), but the model is calibrated over both, and the accuracy and the
  agreement are both `19/50`.
* `first_question_alone`: the first question alone has accuracy `12/25` and agreement `19/50`.
* `constant_half`: a model that always gives the same answer, right with probability `1/2`, has
  agreement `1`, accuracy `1/2`, and is not calibrated.
* `one_question_numbers`: for the probabilities `1/2, 3/10, 1/5`, two samples agree with
  probability `19/50`, and `19/50 ≤ 1/2 ≤ √(19/50)`.
-/

open Finset MathlibExt.Probability.FiniteProbability
open MathlibExt.InformationTheory.CollisionSeedObstruction
open Cslib.MachineLearning.LanguageModels.AgreementAndAccuracy

namespace CSLibExtTest.MachineLearning.LanguageModels.AgreementAndAccuracy

-- The model: the same probabilities of the three answers for both questions.
noncomputable def model : Fin 2 → Fin 3 → ℝ := fun _ => ![1 / 2, 3 / 10, 1 / 5]

-- The probabilities of being right: too high for the first question, too low for the second.
noncomputable def right : Fin 2 → Fin 3 → ℝ :=
  ![![3 / 5, 2 / 5, 3 / 10], ![2 / 5, 1 / 5, 1 / 10]]

-- Equal weights.
noncomputable def weights : Fin 2 → ℝ := fun _ => 1 / 2

theorem collision_model (x : Fin 2) : collision (model x) = 19 / 50 := by
  simp [collision, model, Fin.sum_univ_three]
  norm_num

theorem calibrated_together :
    IsCalibrated weights model right ∧ accuracy weights model right = 19 / 50 ∧
      agreement weights model = 19 / 50 := by
  have hcal : IsCalibrated weights model right := by
    intro p _
    simp only [levelSet, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    by_cases h1 : (1 / 2 : ℝ) = p
    · subst h1
      norm_num [model, right, weights]
    by_cases h2 : (3 / 10 : ℝ) = p
    · subst h2
      norm_num [model, right, weights]
    by_cases h3 : (1 / 5 : ℝ) = p
    · subst h3
      norm_num [model, right, weights]
    rw [one_div] at h1 h3
    simp [model, h1, h2, h3]
  have hag : agreement weights model = 19 / 50 := by
    simp only [agreement, collision_model, weights, Fin.sum_univ_two]
    norm_num
  have hπ : ∀ x y, 0 ≤ model x y := by
    intro x y
    fin_cases y <;> norm_num [model]
  exact ⟨hcal, (accuracy_eq_agreement weights hπ hcal).trans hag, hag⟩

theorem first_question_alone :
    accuracy ![1, 0] model right = 12 / 25 ∧ agreement ![1, 0] model = 19 / 50 := by
  constructor
  · simp [accuracy, model, right, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · simp only [agreement, collision_model, Fin.sum_univ_two]
    norm_num

-- A model that always gives the first of two answers to its one question.
noncomputable def constantModel : Fin 1 → Fin 2 → ℝ := fun _ y => if y = 0 then 1 else 0

theorem constant_half :
    agreement (fun _ => 1) constantModel = 1 ∧
      accuracy (fun _ => 1) constantModel (fun _ _ => 1 / 2) = 1 / 2 ∧
      ¬ IsCalibrated (fun _ => 1) constantModel (fun _ _ => 1 / 2) := by
  obtain ⟨h1, -, h3, h4⟩ := constant_answer (m := fun _ : Fin 1 => (1 : ℝ)) (by simp)
    (fun _ => (0 : Fin 2)) (fun _ _ => 1 / 2)
  refine ⟨h1, h4 _, fun h => ?_⟩
  have := h3.mp h
  norm_num at this

theorem one_question_numbers :
    expectation (fun z : Fin 3 × Fin 3 => model 0 z.1 * model 0 z.2)
        (fun z => if z.1 = z.2 then 1 else 0) = 19 / 50 ∧
      (19 / 50 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ √(19 / 50) := by
  obtain ⟨h1, h2, h3⟩ := agreement_one_question (model 0)
  have hmax : univ.sup' univ_nonempty (model 0) = 1 / 2 := by
    apply le_antisymm
    · refine sup'_le _ _ fun y _ => ?_
      fin_cases y <;> norm_num [model]
    · exact le_sup' (model 0) (mem_univ (0 : Fin 3))
  have hpos : ∀ y, 0 ≤ model 0 y := by
    intro y
    fin_cases y <;> norm_num [model]
  have hsum : ∑ y, model 0 y = 1 := by
    simp [model, Fin.sum_univ_three]
    norm_num
  rw [collision_model] at h1 h2 h3
  rw [hmax] at h2 h3
  exact ⟨h1, h2 hpos hsum, h3⟩

end CSLibExtTest.MachineLearning.LanguageModels.AgreementAndAccuracy
