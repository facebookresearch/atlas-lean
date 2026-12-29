/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.HiddenObjectSearch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for searching for a hidden object

* Two boxes with probabilities $2/3$ and $1/3$, detection probabilities $1/4$ and $1$, unit
  costs: the greedy plan of two searches starts with the less likely box, at expected cost
  $5/3$ against $11/6$ for the other order; with one search it finds the object with
  probability $1/3$ against $1/6$.
* Three boxes with probabilities $1/2$, $3/10$, $1/5$, detection probabilities $3/10$, $3/5$,
  $9/10$ and costs $1$, $2$, $1$: a greedy plan of six searches starts with the least likely box,
  at expected cost $8633/2000$, against $8843/2000$ when the most likely box is searched twice
  first.
* The empty plan costs $0$, and a greedy plan exists for every length when the costs are
  positive.
-/

open Cslib.Algorithms.Lean.HiddenObjectSearch

namespace CSLibExtTest.Algorithms.Lean.Search.HiddenObjectSearch

/-- The probabilities $2/3$ and $1/3$ of two boxes. -/
noncomputable def p₂ : Fin 2 → ℝ := ![2 / 3, 1 / 3]

/-- The detection probabilities $1/4$ and $1$ of two boxes. -/
noncomputable def q₂ : Fin 2 → ℝ := ![1 / 4, 1]

/-- The less likely box first: expected cost $5/3$ with unit costs. -/
theorem expectedCost_less_likely_first : expectedCost p₂ q₂ (fun _ => 1) [1, 0] = 5 / 3 := by
  simp [expectedCost, notFound, p₂, q₂, Fin.sum_univ_two]
  norm_num

/-- The more likely box first: expected cost $11/6$ with unit costs. -/
theorem expectedCost_more_likely_first : expectedCost p₂ q₂ (fun _ => 1) [0, 1] = 11 / 6 := by
  simp [expectedCost, notFound, p₂, q₂, Fin.sum_univ_two]
  norm_num

/-- With unit costs, searching the less likely box and then the other one is greedy. -/
theorem isGreedy_less_likely_first : IsGreedy p₂ q₂ (fun _ => 1) [1, 0] := by
  intro t k
  fin_cases t <;> fin_cases k <;> norm_num [findProb, p₂, q₂]

/-- The weights of the two boxes are nonnegative. -/
theorem p₂_nonneg : ∀ k, 0 ≤ p₂ k := fun k => by fin_cases k <;> norm_num [p₂]

/-- The detection probabilities of the two boxes lie in $[0, 1]$. -/
theorem q₂_mem : ∀ k, 0 ≤ q₂ k ∧ q₂ k ≤ 1 := fun k => by fin_cases k <;> norm_num [q₂]

/-- The comparison of the two orders follows from the theorems, every hypothesis proved. -/
theorem less_likely_first_le :
    expectedCost p₂ q₂ (fun _ => 1) [1, 0] ≤ expectedCost p₂ q₂ (fun _ => 1) [0, 1] :=
  expectedCost_le_of_isIndexOrder
    (isIndexOrder_of_isGreedy p₂_nonneg q₂_mem (fun _ => zero_le_one) isGreedy_less_likely_first)
    (List.Perm.swap 0 1 [])

/-- With one search, unit costs, searching the less likely box is greedy. -/
theorem isGreedy_one_search : IsGreedy p₂ q₂ (fun _ => 1) [1] := by
  intro t k
  fin_cases t
  fin_cases k <;> norm_num [findProb, p₂, q₂]

/-- One search finds the object with probability $1/3$ in the less likely box and $1/6$ in the
other one. -/
theorem foundProb_one_search : foundProb p₂ q₂ [1] = 1 / 3 ∧ foundProb p₂ q₂ [0] = 1 / 6 := by
  constructor <;> norm_num [foundProb, p₂, q₂, Fin.sum_univ_two]

/-- The comparison of the two single searches follows from the theorem on budgets, every
hypothesis proved. -/
theorem foundProb_one_search_le : foundProb p₂ q₂ [0] ≤ foundProb p₂ q₂ [1] :=
  foundProb_le_of_isGreedy p₂_nonneg q₂_mem isGreedy_one_search rfl

/-- The probabilities $1/2$, $3/10$ and $1/5$ of three boxes. -/
noncomputable def p₃ : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]

/-- The detection probabilities $3/10$, $3/5$ and $9/10$ of three boxes. -/
noncomputable def q₃ : Fin 3 → ℝ := ![3 / 10, 3 / 5, 9 / 10]

/-- The costs $1$, $2$ and $1$ of three boxes. -/
noncomputable def c₃ : Fin 3 → ℝ := ![1, 2, 1]

/-- With three boxes and costs, the plan that searches the least likely box first, then the most
likely box twice, the middle box, and the most likely box twice is greedy. -/
theorem isGreedy_three_boxes : IsGreedy p₃ q₃ c₃ [2, 0, 0, 1, 0, 0] := by
  intro t k
  fin_cases t <;> fin_cases k <;> norm_num [findProb, p₃, q₃, c₃]

/-- The greedy plan of three boxes costs $8633/2000$ on average, and the plan that searches the
most likely box twice first costs $8843/2000$. -/
theorem expectedCost_three_boxes :
    expectedCost p₃ q₃ c₃ [2, 0, 0, 1, 0, 0] = 8633 / 2000 ∧
      expectedCost p₃ q₃ c₃ [0, 0, 2, 1, 0, 0] = 8843 / 2000 := by
  constructor <;> simp [expectedCost, notFound, p₃, q₃, c₃, Fin.sum_univ_succ] <;> norm_num

/-- The empty plan costs nothing. -/
theorem expectedCost_nil : expectedCost p₃ q₃ c₃ [] = 0 := by
  simp [expectedCost]

/-- With positive costs there is a greedy plan of three boxes of every length. -/
theorem exists_greedy_three_boxes (n : ℕ) :
    ∃ σ : List (Fin 3), σ.length = n ∧ IsGreedy p₃ q₃ c₃ σ :=
  exists_isGreedy p₃ q₃ (fun k => by fin_cases k <;> norm_num [c₃]) n

end CSLibExtTest.Algorithms.Lean.Search.HiddenObjectSearch
