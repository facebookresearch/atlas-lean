/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.RareSuccessGradient
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Gradients from rare successes: tests

Two answers, the second right, with probabilities `3/4` and `1/4` (so `p = 1/4`), and the scores
`-1, 3` of mean `0`; then `G = 3/4`.

* Without a baseline the variance is `27/16`, which is the bound `‖G‖² (1 - p)/p`: with one
  answer in each cell, equality holds.
* With the baseline `b = p` the variance is `3/4`, again the bound.
* With the baseline `b = 1 - p` the estimate is constant and the variance is `0`.
* With two independent answers and no baseline, the enumeration of the four pairs gives the
  variance `27/32`, half of `27/16`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.RareSuccessGradientTests

open Finset Convexity

-- The law `(3/4, 1/4)` on the two answers.
private noncomputable def π₀ : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![3 / 4, 1 / 4] (fun a ↦ by fin_cases a <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

private theorem π₀_weights (a : Fin 2) : π₀.weights a = ![3 / 4, 1 / 4] a :=
  StdSimplex.ofWeights_weights _ _ _ a

-- The second answer is right.
private def r₀ : Fin 2 → ℝ := ![0, 1]

-- The scores `-1, 3`.
private def s₀ : Fin 2 → ℝ := ![-1, 3]

private theorem variance_b (b : ℝ) :
    ∑ y, π₀.weights y * ‖(r₀ y - b) • s₀ y - 3 / 4‖ ^ 2 =
      3 / 4 * (b - 3 / 4) ^ 2 + 1 / 4 * (3 * (1 - b) - 3 / 4) ^ 2 := by
  simp [Fin.sum_univ_two, π₀_weights, r₀, s₀, Real.norm_eq_abs, sq_abs]
  ring

example : ∑ y, π₀.weights y * ‖(r₀ y - 0) • s₀ y - 3 / 4‖ ^ 2 = 27 / 16 ∧
    ‖(3 / 4 : ℝ)‖ ^ 2 * ((1 - 1 / 4) / (1 / 4)) = 27 / 16 := by
  rw [variance_b, Real.norm_eq_abs, sq_abs]
  constructor <;> norm_num

example : ∑ y, π₀.weights y * ‖(r₀ y - 1 / 4) • s₀ y - 3 / 4‖ ^ 2 = 3 / 4 ∧
    ‖(3 / 4 : ℝ)‖ ^ 2 * ((1 - 2 * (1 / 4)) ^ 2 / (1 / 4 * (1 - 1 / 4))) = 3 / 4 := by
  rw [variance_b, Real.norm_eq_abs, sq_abs]
  constructor <;> norm_num

example : ∑ y, π₀.weights y * ‖(r₀ y - 3 / 4) • s₀ y - 3 / 4‖ ^ 2 = 0 := by
  rw [variance_b]
  norm_num

-- The hypotheses of the two theorems hold for this example.
private theorem hp₀ : ∑ y, π₀.weights y * r₀ y = 1 / 4 := by
  simp [Fin.sum_univ_two, π₀_weights, r₀]

private theorem hs₀ : ∑ y, π₀.weights y • s₀ y = 0 := by
  simp [Fin.sum_univ_two, π₀_weights, s₀]
  norm_num

private theorem hG₀ : ∑ y, π₀.weights y • (r₀ y • s₀ y) = 3 / 4 := by
  simp [Fin.sum_univ_two, π₀_weights, r₀, s₀]
  norm_num

private theorem hr₀ : ∀ y, r₀ y = 0 ∨ r₀ y = 1 := fun y ↦ by fin_cases y <;> simp [r₀]

example : ‖(3 / 4 : ℝ)‖ ^ 2 * ((1 - 1 / 4) / (1 / 4)) ≤
    ∑ y, π₀.weights y * ‖r₀ y • s₀ y - 3 / 4‖ ^ 2 :=
  (Cslib.MachineLearning.VerifiableRewards.RareSuccessGradient.variance_rare_success π₀ r₀ hr₀
    hp₀ (by norm_num) (by norm_num) s₀ hs₀ hG₀ 0).2.2.2.2.1

/-! ### Two answers by enumeration -/

example : ∑ y : Fin 2 → Fin 2, (∏ i, π₀.weights (y i)) *
    ‖(1 / ((2 : ℕ) : ℝ)) • ∑ i, r₀ (y i) • s₀ (y i) - 3 / 4‖ ^ 2 = 27 / 32 := by
  rw [← Equiv.sum_comp (piFinTwoEquiv (fun _ : Fin 2 ↦ Fin 2)).symm, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.prod_univ_two, π₀_weights, r₀, s₀, Real.norm_eq_abs, sq_abs]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.RareSuccessGradientTests
