/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.AttemptBudget
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for spreading a budget of attempts over questions

* For two questions of weight $1$ with the probabilities $1/2$ and $1/100$, the allocation of all
  $4$ attempts to the first question solves $15/16$ questions on average, and every allocation of
  $4$ attempts solves at most as many; the equal split solves $7699/10000$.

The example has no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.AttemptBudget

open Finset Cslib.MachineLearning.VerifiableRewards.AttemptBudget

/-- For two questions of weight $1$ with the probabilities $1/2$ and $1/100$, the allocation of all
$4$ attempts to the first question solves $15/16$ questions on average, and every allocation of
$4$ attempts solves at most as many; the equal split solves $7699/10000$. -/
example :
    ∑ q, (1 : ℝ) * (1 - (1 - (![1 / 2, 1 / 100] : Fin 2 → ℝ) q) ^ (![4, 0] : Fin 2 → ℕ) q) =
      15 / 16 ∧
    (∀ k' : Fin 2 → ℕ, ∑ q, k' q = 4 →
      ∑ q, (1 : ℝ) * (1 - (1 - (![1 / 2, 1 / 100] : Fin 2 → ℝ) q) ^ k' q) ≤ 15 / 16) ∧
    ∑ q, (1 : ℝ) * (1 - (1 - (![1 / 2, 1 / 100] : Fin 2 → ℝ) q) ^ (![2, 2] : Fin 2 → ℕ) q) =
      7699 / 10000 := by
  have hval : ∑ q, (1 : ℝ) * (1 - (1 - (![1 / 2, 1 / 100] : Fin 2 → ℝ) q) ^
      (![4, 0] : Fin 2 → ℕ) q) = 15 / 16 := by
    simp [Fin.sum_univ_two]; norm_num
  refine ⟨hval, fun k' hk' => ?_, by simp [Fin.sum_univ_two]; norm_num⟩
  rw [← hval]
  refine sum_solved_le_of_level (w := fun _ => 1) (c := 1 / 32) (fun _ => zero_le_one)
    (fun q => by fin_cases q <;> norm_num) (fun q => by fin_cases q <;> norm_num)
    (fun q hq => ?_) (fun q => ?_) ?_
  · fin_cases q
    · norm_num
    · simp at hq
  · fin_cases q <;> norm_num
  · rw [hk']; simp [Fin.sum_univ_two]

end CSLibExtTest.MachineLearning.VerifiableRewards.AttemptBudget
