/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.RepeatedFiltering
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for repeated filtering with the same checker

* The example with three answers: the right answer has probability `25/27` and `25/29` after two
  and three rounds, while the mean acceptance rate goes from `13/50` to `27/52` and
  never goes down.
* Zero rounds leave the policy unchanged.
* A checker with two rates, `9/10` on the right answers and `3/10` on the wrong ones, from a
  success rate of `1/10`: `1/4` after one round, and the success rate tends to `1`.
* A checker that accepts nothing: after one round every weight is `0`.

Every hypothesis of the statements is proved.
-/

open Finset Filter Topology Cslib.MachineLearning.RepeatedFiltering

namespace CSLibExtTest.MachineLearning.RepeatedFiltering

/-- The example policy is nonnegative. -/
theorem threeAnswers_nonneg (y : Fin 3) : 0 ≤ threeAnswers y := by
  fin_cases y <;> norm_num [threeAnswers]

/-- The example policy sums to `1`. -/
theorem threeAnswers_sum : ∑ y, threeAnswers y = 1 := by
  simp [threeAnswers, Fin.sum_univ_three]
  norm_num

/-- The example rates are nonnegative. -/
theorem threeRates_nonneg (y : Fin 3) : 0 ≤ threeRates y := by
  fin_cases y <;> norm_num [threeRates]

/-- **Rounds 2 and 3 of the example.** The right answer has probability `25/27`, then `25/29`. -/
theorem three_rounds :
    filterRounds threeAnswers threeRates 2 0 = 25 / 27 ∧
      filterRounds threeAnswers threeRates 3 0 = 25 / 29 := by
  obtain ⟨-, -, h, -, -⟩ := up_once_then_down
  rw [h 2 (by norm_num), h 3 (by norm_num)]
  norm_num

/-- **The mean acceptance rate of the example.** It is `13/50` before any round and `27/52`
after one round, and it never goes down. -/
theorem three_meanAcceptance :
    meanAcceptance threeAnswers threeRates 0 = 13 / 50 ∧
      meanAcceptance threeAnswers threeRates 1 = 27 / 52 ∧
      Monotone (meanAcceptance threeAnswers threeRates) := by
  obtain ⟨hf, -, -, -⟩ := filterRounds_formula_and_limit threeAnswers_nonneg threeAnswers_sum
    threeRates_nonneg
  refine ⟨?_, ?_, (meanAcceptance_rounds threeAnswers_nonneg threeAnswers_sum
    threeRates_nonneg).1⟩
  · simp only [meanAcceptance, hf, Fin.sum_univ_three]
    norm_num [threeAnswers, threeRates]
  · simp only [meanAcceptance, hf, Fin.sum_univ_three]
    norm_num [threeAnswers, threeRates]

/-- **Zero rounds.** Without any round the policy is the starting one. -/
theorem zero_rounds (π₀ a : Fin 3 → ℝ) : filterRounds π₀ a 0 = π₀ := rfl

/-- A policy on two answers with success rate `1/10`. -/
noncomputable def rareRight : Fin 2 → ℝ := ![1 / 10, 9 / 10]

/-- A checker with rate `9/10` on the right answer `0` and `3/10` on the wrong answer `1`. -/
noncomputable def twoRates : Fin 2 → ℝ := ![9 / 10, 3 / 10]

/-- **A checker with two rates.** From a success rate of `1/10`, one round gives `1/4`, and the
success rate tends to `1`. -/
theorem two_rates :
    ∑ y ∈ ({0} : Finset (Fin 2)), filterRounds rareRight twoRates 1 y = 1 / 4 ∧
      Tendsto (fun k => ∑ y ∈ ({0} : Finset (Fin 2)), filterRounds rareRight twoRates k y)
        atTop (𝓝 1) := by
  have hπ : ∀ y, 0 ≤ rareRight y := fun y => by fin_cases y <;> norm_num [rareRight]
  have hπ1 : ∑ y, rareRight y = 1 := by simp [rareRight, Fin.sum_univ_two]; norm_num
  have ha : ∀ y, 0 ≤ twoRates y := fun y => by fin_cases y <;> norm_num [twoRates]
  obtain ⟨-, h⟩ := successRate_rounds ({0} : Finset (Fin 2)) hπ hπ1 ha
  obtain ⟨hform, -, hlim⟩ := h (9 / 10) (3 / 10) (by norm_num) (by norm_num)
    (fun y hy => by rw [mem_singleton] at hy; subst hy; rfl)
    (fun y hy => by
      fin_cases y
      · simp at hy
      · rfl)
  refine ⟨?_, hlim (by simp [rareRight])⟩
  rw [hform]
  simp [rareRight]
  norm_num

/-- **A checker that accepts nothing.** After one round every weight is `0`. -/
theorem accepts_nothing (y : Fin 2) : filterRounds rareRight (fun _ => 0) 1 y = 0 := by
  have hπ : ∀ y, 0 ≤ rareRight y := fun y => by fin_cases y <;> norm_num [rareRight]
  have hπ1 : ∑ y, rareRight y = 1 := by simp [rareRight, Fin.sum_univ_two]; norm_num
  rw [(filterRounds_formula_and_limit hπ hπ1 fun _ => le_rfl).1]
  simp

end CSLibExtTest.MachineLearning.RepeatedFiltering
