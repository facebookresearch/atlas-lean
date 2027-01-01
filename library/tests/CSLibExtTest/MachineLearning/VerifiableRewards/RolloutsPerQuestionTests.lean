/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.RolloutsPerQuestion
import Mathlib.Tactic

/-!
# Rollouts per question: tests

* Without a baseline: two equally likely questions with two equally likely rollouts and gradients
  `0, 1` and `2, 3`. Then `V_b = 1` and `V_w = 1/4`, two questions with two rollouts each give the
  variance `9/16`, and with a cost `4` per question the best real number of rollouts is `1`.
* With the leave-one-out baseline: one question with two equally likely rollouts of rewards `0, 1`
  and scores `-1, 1`. Then `A = 0` and `B = 1/2`, and the variance of the estimate is `1/4` with
  two rollouts and `1/12` with three.
* Two questions with rewards `0, 1` and `0, 3` and the same scores: `V' = 1/4` and `B̄ = 5/2`, so
  the best real number of rollouts per question is `1 + √10`.
* The estimate with the leave-one-out baseline is the leave-one-out REINFORCE direction when the
  vectors are the gradients of the log-probabilities.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.RolloutsPerQuestionTests

open Finset Cslib.MachineLearning.VerifiableRewards.RolloutsPerQuestion
open scoped Gradient

/-! ### Without a baseline -/

-- Equally likely questions and rollouts.
private noncomputable def half2 : Fin 2 → ℝ := fun _ ↦ 1 / 2

private noncomputable def halfp : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2

-- The gradients `0, 1` for the first question and `2, 3` for the second.
private def g₀ : Fin 2 → Fin 2 → ℝ := fun x a ↦ 2 * (x : ℝ) + a

private theorem g₀_values : betweenVar half2 halfp g₀ = 1 ∧ withinVar half2 halfp g₀ = 1 / 4 := by
  simp [betweenVar, withinVar, totalMean, condMean, Fin.sum_univ_two, half2, halfp, g₀]
  norm_num

example : ∑ b : Fin 2 → Fin 2 × (Fin 2 → Fin 2), sampleWeight half2 halfp b *
    ‖(1 / ((2 : ℕ) * (2 : ℕ) : ℝ)) • ∑ i, ∑ j, g₀ (b i).1 ((b i).2 j) -
      totalMean half2 halfp g₀‖ ^ 2 = 9 / 16 := by
  rw [(sum_sampleWeight_mul_norm_sq_sub (by norm_num) (by norm_num) half2
    (by simp [half2]) halfp (fun x ↦ by simp [halfp]) g₀).1, g₀_values.1,
    g₀_values.2]
  norm_num

example : √(4 * withinVar half2 halfp g₀ / betweenVar half2 halfp g₀) = 1 := by
  rw [g₀_values.1, g₀_values.2]
  norm_num

/-! ### With the leave-one-out baseline -/

-- The rewards `0, 1` and the scores `-1, 1`.
private def R₁ : Fin 2 → ℝ := fun a ↦ a

private def s₁ : Fin 2 → ℝ := fun a ↦ 2 * (a : ℝ) - 1

private theorem coef_values : coefA (half2) R₁ s₁ = 0 ∧ coefB half2 R₁ s₁ = 1 / 2 := by
  simp [coefA, coefB, rewardVar, Fin.sum_univ_two, half2, R₁, s₁]
  norm_num

private theorem variance_one (N : ℕ) (hN : 2 ≤ N) :
    ∑ y : Fin N → Fin 2, (∏ j, half2 (y j)) *
        ‖baselineEstimate R₁ s₁ y - ∑ a, half2 a • (R₁ a • s₁ a)‖ ^ 2 =
      1 / 2 / (N * (N - 1)) := by
  have h := (sum_sampleWeight_mul_norm_sq_baselineEstimate_sub (M := 1) le_rfl hN
    (fun _ : Fin 1 ↦ (1 : ℝ)) (by simp) (fun _ ↦ half2) (fun _ ↦ by simp [half2])
    (fun _ ↦ R₁) (fun _ ↦ s₁) (fun _ ↦ by simp [half2, s₁, Fin.sum_univ_two]; norm_num)).2.1 0
  simp only [condMean] at h
  rw [h, coef_values.1, coef_values.2]
  simp

example : ∑ y : Fin 2 → Fin 2, (∏ j, half2 (y j)) *
    ‖baselineEstimate R₁ s₁ y - ∑ a, half2 a • (R₁ a • s₁ a)‖ ^ 2 = 1 / 4 := by
  rw [variance_one 2 le_rfl]
  norm_num

example : ∑ y : Fin 3 → Fin 2, (∏ j, half2 (y j)) *
    ‖baselineEstimate R₁ s₁ y - ∑ a, half2 a • (R₁ a • s₁ a)‖ ^ 2 = 1 / 12 := by
  rw [variance_one 3 (by norm_num)]
  norm_num

/-! ### Two questions with the leave-one-out baseline -/

-- The rewards `0, 1` for the first question and `0, 3` for the second, with the scores `-1, 1`.
private def R₂ : Fin 2 → Fin 2 → ℝ := fun x a ↦ (2 * (x : ℝ) + 1) * a

private def s₂ : Fin 2 → Fin 2 → ℝ := fun _ a ↦ 2 * (a : ℝ) - 1

private theorem two_values : betweenVar half2 halfp (fun x a ↦ R₂ x a • s₂ x a) = 1 / 4 ∧
    meanCoefB half2 halfp R₂ s₂ = 5 / 2 := by
  simp [betweenVar, meanCoefB, coefB, rewardVar, totalMean, condMean, Fin.sum_univ_two, half2,
    halfp, R₂, s₂]
  norm_num

example : 1 + √(meanCoefB half2 halfp R₂ s₂ /
    betweenVar half2 halfp (fun x a ↦ R₂ x a • s₂ x a)) = 1 + √10 := by
  rw [two_values.1, two_values.2]
  norm_num

/-! ### The leave-one-out REINFORCE direction -/

example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ}
    (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin K → Y) (θₜ : E) :
    Cslib.MachineLearning.LeaveOneOutBaseline.leaveOneOutDirection π r x y θₜ =
      baselineEstimate (r x) (fun z ↦ ∇ (fun θ ↦ Real.log (π θ x z)) θₜ) y :=
  rfl

end CSLibExtTest.MachineLearning.VerifiableRewards.RolloutsPerQuestionTests
