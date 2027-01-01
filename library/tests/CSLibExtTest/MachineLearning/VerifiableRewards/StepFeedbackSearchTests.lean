/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.VerifiableRewards.StepFeedbackSearch

/-!
# Finding a right solution of H steps: tests

* Two choices and three steps: 8 attempts with a checker of the answer, 4 with a checker of the
  steps.
* One choice, or no step: one attempt.
* The checker of the steps replies with the first wrong step.
-/

public section

namespace CSLibExtTest.MachineLearning.VerifiableRewards.StepFeedbackSearchTests

open Cslib.MachineLearning.VerifiableRewards.StepFeedbackSearch

-- Two choices and three steps, checker of the answer: 7 attempts miss some solution, 8 suffice.
example : (∀ x : ℕ → Fin 3 → Bool, ∃ s : Fin 3 → Bool, ∀ j < 7, x j ≠ s) ∧
    ∃ x : ℕ → Fin 3 → Bool, ∀ s : Fin 3 → Bool, ∃ j < 8, x j = s := by
  simpa using answerChecker_worstCase (A := Bool) 3

-- Two choices and three steps, checker of the steps: 3 attempts miss some solution, 4 suffice.
example : (∀ σ : List (Option (Fin 3)) → Fin 3 → Bool, ∃ s : Fin 3 → Bool,
      ∀ j < 3, σ (stepReplies σ s j) ≠ s) ∧
    ∃ σ : List (Option (Fin 3)) → Fin 3 → Bool, ∀ s : Fin 3 → Bool,
      ∃ j < 4, σ (stepReplies σ s j) = s := by
  simpa using stepChecker_worstCase (A := Bool) 3

-- One choice: one attempt suffices with either checker.
example (H : ℕ) : (∃ x : ℕ → Fin H → Unit, ∀ s : Fin H → Unit, ∃ j < 1, x j = s) ∧
    ∃ σ : List (Option (Fin H)) → Fin H → Unit, ∀ s : Fin H → Unit,
      ∃ j < 1, σ (stepReplies σ s j) = s := by
  refine ⟨?_, ?_⟩
  · simpa using (answerChecker_worstCase (A := Unit) H).2
  · simpa using (stepChecker_worstCase (A := Unit) H).2

-- No step: one attempt suffices with either checker, whatever the number of choices.
example (A : Type) [Fintype A] [Nonempty A] :
    (∃ x : ℕ → Fin 0 → A, ∀ s : Fin 0 → A, ∃ j < 1, x j = s) ∧
    ∃ σ : List (Option (Fin 0)) → Fin 0 → A, ∀ s : Fin 0 → A,
      ∃ j < 1, σ (stepReplies σ s j) = s := by
  refine ⟨?_, ?_⟩
  · simpa using (answerChecker_worstCase (A := A) 0).2
  · simpa using (stepChecker_worstCase (A := A) 0).2

-- The attempt `(true, false, true)` against the right solution `(true, true, true)`: the first
-- wrong step is step `1`.
example : firstWrongStep (H := 3) ![true, false, true] ![true, true, true] = some 1 := by
  unfold firstWrongStep
  split_ifs with hne
  · congr 1
    refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    revert y
    decide
  · exact hne ⟨1, by simp⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.StepFeedbackSearchTests
