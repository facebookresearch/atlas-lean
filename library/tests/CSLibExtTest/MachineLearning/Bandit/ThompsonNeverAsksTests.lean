/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ThompsonNeverAsks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Thompson sampling with an arm that shows the best one

* Three candidates: after candidate $0$ paid $0$, the candidates $1$ and $2$ agree with the
  record, and Thompson sampling gives each of them the weight $1/2$ and the other arms $0$.
* Seven candidates and nine rounds: Thompson sampling has Bayes regret $3$, the least Bayes regret
  is $1$.
* Two candidates and five rounds: Thompson sampling has the least Bayes regret $1/2$.
* Three candidates and two rounds: Thompson sampling and asking first both have Bayes regret $1$,
  the least value.
* No candidate, or no round: the least Bayes regret is $0$.
* Over one round, asking first has one round with reward $0$, whatever the good candidate.
-/

namespace Cslib.MachineLearning.Bandit.ThompsonNeverAsks.Tests

open Finset

-- The record of one round in which candidate `0` of three paid `0`.
private def failedZero : Record 3 1 := fun _ => (some 0, .inr false)

-- The candidates `1` and `2` agree with that record.
private theorem consistent_failedZero : consistent failedZero = {1, 2} := by
  decide

/-- With three candidates, after candidate $0$ paid $0$, Thompson sampling gives the weight $1/2$
to each of the candidates $1$ and $2$, the weight $0$ to candidate $0$ and to the arm $\star$. -/
theorem failed_candidate_weights :
    thompson 1 failedZero (some 1) = 1 / 2 ∧ thompson 1 failedZero (some 2) = 1 / 2 ∧
      thompson 1 failedZero (some 0) = 0 ∧ thompson 1 failedZero none = 0 := by
  simp only [thompson, ↓reduceIte, consistent_failedZero]
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp

/-- With seven candidates and nine rounds, Thompson sampling has Bayes regret $3$, while the least
Bayes regret of a policy is $1$. -/
theorem seven_candidates :
    bayesRegret (thompson (K := 7)) 9 = 3 ∧
      IsLeast {r | ∃ π : (t : ℕ) → Record 7 t → Arm 7 → ℝ, IsPolicy π ∧ bayesRegret π 9 = r}
        1 := by
  obtain ⟨-, -, hleast, h4⟩ := isLeast_bayesRegret 7 9
  obtain ⟨h1, h2⟩ := h4 (by norm_num) (by norm_num)
  rw [h1] at hleast
  refine ⟨?_, hleast⟩
  rw [h2]
  norm_num

/-- With two candidates and five rounds, Thompson sampling has Bayes regret $1/2$, the least
Bayes regret of a policy. -/
theorem two_candidates :
    bayesRegret (thompson (K := 2)) 5 = 1 / 2 ∧
      IsLeast {r | ∃ π : (t : ℕ) → Record 2 t → Arm 2 → ℝ, IsPolicy π ∧ bayesRegret π 5 = r}
        (1 / 2) := by
  obtain ⟨-, -, hleast, -⟩ := isLeast_bayesRegret 2 5
  have hS : min 1 (∑ s ∈ range (min 5 2), ((2 : ℕ) - 1 - (s : ℝ)) / (2 : ℕ)) = 1 / 2 := by
    norm_num [sum_range_succ]
  rw [hS] at hleast
  refine ⟨?_, hleast⟩
  rw [thompson_regret.2.2 5 (by norm_num) (by norm_num)]
  norm_num

/-- With three candidates and two rounds, Thompson sampling and asking first both have Bayes
regret $1$, the least Bayes regret of a policy. -/
theorem three_candidates :
    bayesRegret (thompson (K := 3)) 2 = 1 ∧ bayesRegret (askFirst (K := 3)) 2 = 1 ∧
      IsLeast {r | ∃ π : (t : ℕ) → Record 3 t → Arm 3 → ℝ, IsPolicy π ∧ bayesRegret π 2 = r}
        1 := by
  obtain ⟨-, -, hleast, -⟩ := isLeast_bayesRegret 3 2
  have hS : min 1 (∑ s ∈ range (min 2 3), ((3 : ℕ) - 1 - (s : ℝ)) / (3 : ℕ)) = 1 := by
    norm_num [sum_range_succ]
  rw [hS] at hleast
  refine ⟨?_, ?_, hleast⟩
  · rw [thompson_regret.2.2 2 (by norm_num) (by norm_num)]
    norm_num
  · rw [askFirst_regret.2.2 2 (by norm_num)]
    norm_num

/-- With no candidate, the least Bayes regret over two rounds is $0$. -/
theorem no_candidate :
    IsLeast {r | ∃ π : (t : ℕ) → Record 0 t → Arm 0 → ℝ, IsPolicy π ∧ bayesRegret π 2 = r}
      0 := by
  obtain ⟨-, -, hleast, -⟩ := isLeast_bayesRegret 0 2
  simpa using hleast

/-- With no round, the least Bayes regret with $4$ candidates is $0$. -/
theorem no_round :
    IsLeast {r | ∃ π : (t : ℕ) → Record 4 t → Arm 4 → ℝ, IsPolicy π ∧ bayesRegret π 0 = r}
      0 := by
  obtain ⟨-, -, hleast, -⟩ := isLeast_bayesRegret 4 0
  simpa using hleast

/-- Over one round, asking first has one round with reward $0$, whatever the good
candidate among five. -/
theorem askFirst_one_round (J : Fin 5) : expectSum askFirst miss J 1 0 Fin.elim0 = 1 := by
  rw [askFirst_regret.2.1 J 1]
  norm_num

end Cslib.MachineLearning.Bandit.ThompsonNeverAsks.Tests
