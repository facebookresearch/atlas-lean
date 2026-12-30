/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.SeveralAttempts

/-!
# Tests for several attempts at an uncertain answer

* Two answers, right with probabilities `3/5` and `2/5`. With one attempt the most likely answer
  is optimal. With two attempts it is not: the best law is `(3/5, 2/5)`, with success `19/25`
  against `3/5` for the most likely answer.
* An answer that cannot be right: with probabilities `(1/2, 1/2, 0)` and two attempts, every
  maximizer gives it probability `0`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SeveralAttempts

open Finset MathlibExt.Analysis.Convex.ConstrainedOptimization
open Cslib.MachineLearning.VerifiableRewards

-- The probabilities `(3/5, 2/5)` that the two answers are right.
private noncomputable def b : Fin 2 → ℝ := ![3 / 5, 2 / 5]

-- The probabilities are nonnegative.
private theorem b_nonneg (y : Fin 2) : 0 ≤ b y := by fin_cases y <;> norm_num [b]

/-- With one attempt, the most likely answer is optimal. -/
example : IsMaxOn (fun π : Fin 2 → ℝ ↦ ∑ y, b y * (1 - (1 - π y) ^ 1)) (simplex 2)
    (Pi.single 0 1) :=
  ((severalAttempts_isMaxOn_iff b b_nonneg le_rfl).2.1 rfl 0).2 fun y ↦ by
    fin_cases y <;> norm_num [b]

/-- With two attempts, the most likely answer is not optimal. -/
example : ¬ IsMaxOn (fun π : Fin 2 → ℝ ↦ ∑ y, b y * (1 - (1 - π y) ^ 2)) (simplex 2)
    (Pi.single 0 1) := by
  rw [(severalAttempts_isMaxOn_iff b b_nonneg (by norm_num : 1 ≤ 2)).2.2 le_rfl 0]
  intro h
  have := h 1 (by decide)
  norm_num [b] at this

/-- With two attempts, the best law gives each answer its probability of being right. -/
example : IsMaxOn (fun π : Fin 2 → ℝ ↦ ∑ y, b y * (1 - (1 - π y) ^ 2)) (simplex 2) b := by
  have h := (severalAttempts_best_law b b_nonneg ⟨0, by norm_num [b]⟩).2.2.2 rfl
  have hb : (fun y ↦ b y / ∑ z, b z) = b := by
    funext y
    rw [Fin.sum_univ_two]
    norm_num [b]
  rw [hb] at h
  exact h

/-- With two attempts, the best law succeeds with probability `19/25`, the most likely answer with
probability `3/5`. -/
example : ∑ y, b y * (1 - (1 - b y) ^ 2) = 19 / 25 ∧
    ∑ y, b y * (1 - (1 - (Pi.single 0 1 : Fin 2 → ℝ) y) ^ 2) = 3 / 5 := by
  constructor
  · rw [Fin.sum_univ_two]; norm_num [b]
  · rw [Fin.sum_univ_two]; norm_num [b]

-- The probabilities `(1/2, 1/2, 0)`: the third answer cannot be right.
private noncomputable def c : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- With two attempts, every maximizer gives probability `0` to the answer that cannot be right. -/
example (π : Fin 3 → ℝ) (hπ : π ∈ simplex 3)
    (hmax : IsMaxOn (fun π : Fin 3 → ℝ ↦ ∑ y, c y * (1 - (1 - π y) ^ 2)) (simplex 3) π) :
    π 2 = 0 := by
  obtain ⟨l, -, hl⟩ := (severalAttempts_best_law c (fun y ↦ by fin_cases y <;> norm_num [c])
    ⟨0, by norm_num [c]⟩).2.1 2 le_rfl π hπ hmax
  rw [(hl 2).1]
  norm_num [c]

end CSLibExtTest.MachineLearning.VerifiableRewards.SeveralAttempts
