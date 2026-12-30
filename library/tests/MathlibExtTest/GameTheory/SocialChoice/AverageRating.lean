/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AverageRating
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for strategic ratings under the average rule

* For the scores $0.1$, $0.2$ and $0.9$, the reports $0$, $0$ and $1$ form a pure Nash equilibrium
  with outcome $1/3$, the reports $0.1$, $0.2$ and $0.9$ do not, and every pure Nash equilibrium has
  the outcome $1/3$.
* For one rater of score $1$ and three of score $0$, the reports $1$, $0$, $0$ and $0$ form a pure
  Nash equilibrium with outcome $1/4$.

The third example assumes reports that form a pure Nash equilibrium for the scores $0.1$, $0.2$ and
$0.9$; the others assume no hypothesis.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.AverageRating

open _root_.MathlibExt.GameTheory.SocialChoice.AverageRating
open scoped unitInterval
open _root_.MathlibExt.Probability.FiniteProbability (sampleMean_eq_sum_div)

-- The scores `0.1`, `0.2` and `0.9`.
private noncomputable def scores : Fin 3 → ℝ := ![1 / 10, 1 / 5, 9 / 10]

-- The reports `0`, `0` and `1`.
private def extreme : Fin 3 → I := ![0, 0, 1]

-- The truthful reports `0.1`, `0.2` and `0.9`.
private noncomputable def truthful : Fin 3 → I :=
  ![⟨1 / 10, by norm_num, by norm_num⟩, ⟨1 / 5, by norm_num, by norm_num⟩,
    ⟨9 / 10, by norm_num, by norm_num⟩]

-- The reports `0`, `0` and `1` average `1/3`.
private lemma outcome_extreme : outcome extreme = 1 / 3 := by
  simp [outcome, sampleMean_eq_sum_div, extreme, Fin.sum_univ_three]

/-- For the scores $0.1$, $0.2$ and $0.9$, the reports $0$, $0$ and $1$ form a pure Nash equilibrium
with outcome $1/3$. -/
example : (game scores).IsNash extreme ∧ outcome extreme = 1 / 3 := by
  refine ⟨?_, outcome_extreme⟩
  rw [isNash_iff (by norm_num), outcome_extreme]
  intro i
  fin_cases i <;> simp [scores, extreme] <;> norm_num

/-- For the scores $0.1$, $0.2$ and $0.9$, the truthful reports do not form a pure Nash equilibrium.
-/
example : ¬ (game scores).IsNash truthful := by
  rw [isNash_iff (by norm_num)]
  intro h
  have ho : outcome truthful = 2 / 5 := by
    simp [outcome, sampleMean_eq_sum_div, truthful, Fin.sum_univ_three]
    norm_num
  have := (h 2).1
  rw [ho] at this
  have := this (by simp [scores]; norm_num)
  simp [truthful] at this
  norm_num at this

/-- For the scores $0.1$, $0.2$ and $0.9$, every pure Nash equilibrium has the outcome $1/3$. -/
example (r : Fin 3 → I) (h : (game scores).IsNash r) : outcome r = 1 / 3 := by
  have hx : (game scores).IsNash extreme := by
    rw [isNash_iff (by norm_num), outcome_extreme]
    intro i
    fin_cases i <;> simp [scores, extreme] <;> norm_num
  rw [outcome_eq_of_isNash (by norm_num) scores h hx, outcome_extreme]

/-- For one rater of score $1$ and three of score $0$, the reports $1$, $0$, $0$ and $0$ form a Nash
equilibrium with outcome $1/4$. -/
example : (game ![1, 0, 0, 0]).IsNash (![1, 0, 0, 0] : Fin 4 → I) ∧
    outcome (![1, 0, 0, 0] : Fin 4 → I) = 1 / 4 := by
  have ho : outcome (![1, 0, 0, 0] : Fin 4 → I) = 1 / 4 := by
    simp [outcome, sampleMean_eq_sum_div, Fin.sum_univ_four]
  refine ⟨?_, ho⟩
  rw [isNash_iff (by norm_num), ho]
  intro i
  fin_cases i <;> norm_num

end MathlibExtTest.GameTheory.SocialChoice.AverageRating
