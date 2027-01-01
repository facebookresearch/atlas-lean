/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.AStarReopening
import Mathlib.Tactic.NormNum

/-!
# Tests for reopening in A\* graph search on a family, ties by insertion

The examples list the actions of the family for $m = 2$, evaluate a move down, a self-loop and the
heuristic for $m = 3$, give a state and an action at which the heuristic is not consistent for
$m = 2$, the least cost $2069$ for $m = 10$, the outcome of the search with reopening for $m = 10$
with $1024$ removals, the plan of cost $4113$ that the search without reopening returns for
$m = 10$, the plans of cost $7$ that both searches return for $m = 1$, and the outcome of the
search with the heuristic $0$ for $m = 10$ with $11$ removals. No example assumes a hypothesis.
-/

open scoped NNReal ENNReal

namespace Cslib.Planning.AStarReopening

open Cslib.Planning.DeterministicSearch

/-- For $m = 2$, the actions at the goal are listed as $0, 1, 2, 3$. -/
example : FinEnum.toList ((reopenFamily 2).Action 0) = [0, 1, 2, 3] := by
  decide

/-- For $m = 3$, the move from the state $3$ down to the state $1$ costs $2^3 - 2^2 + 2 = 6$. -/
example : (reopenFamily 3).step 3 1 = 1 ∧ (reopenFamily 3).stepCost 3 1 = 6 := by
  refine ⟨by decide, ?_⟩
  norm_num

/-- For $m = 3$, the action $3$ at the state $1$ stays at $1$ at cost $1$. -/
example : (reopenFamily 3).step 1 3 = 1 ∧ (reopenFamily 3).stepCost 1 3 = 1 := by
  refine ⟨by decide, ?_⟩
  norm_num

/-- For $m = 3$, the heuristic is $8$ at the state $2$ and $0$ at the start $4$. -/
example : reopenHeuristic 3 2 = 8 ∧ reopenHeuristic 3 4 = 0 := by
  norm_num [reopenHeuristic]

/-- For $m = 2$, some state and action of the family make the heuristic not consistent. -/
example : ∃ s a, (reopenFamily 2).stepCost s a +
    reopenHeuristic 2 ((reopenFamily 2).step s a) < reopenHeuristic 2 s :=
  (reopenFamily_facts 2).2.2.1 le_rfl

/-- For $m = 10$, the least cost from the start to the goal is $2069$. -/
example : (reopenFamily 10).optimalCost (reopenFamily 10).initial = 2069 := by
  rw [(reopenFamily_facts 10).2.2.2]
  norm_num

/-- For $m = 10$, A\* graph search with reopening and ties broken by earliest insertion has spent
an allowance of $1024$ removals with a nonempty frontier. -/
example : bestFirst (reopenFamily 10) (fun s _ g => g + reopenHeuristic 10 s) (.graph true) 1024 =
    .exhausted :=
  (bestFirst_reopen 10 (by norm_num)).1 1024 (by norm_num)

/-- For $m = 10$, A\* graph search without reopening and with ties broken by earliest insertion
returns one plan of cost $4113$ for every allowance of at least $12$ removals. -/
example : ∃ sol : (reopenFamily 10).Solution (reopenFamily 10).initial, sol.1.cost = 4113 ∧
    ∀ fuel ≥ 12,
      bestFirst (reopenFamily 10) (fun s _ g => g + reopenHeuristic 10 s) (.graph false) fuel =
        .success sol.1 sol.1.cost := by
  obtain ⟨-, sol, hc, h⟩ := bestFirst_noReopen 10 (by norm_num)
  exact ⟨sol, by rw [hc]; norm_num, h⟩

/-- For $m = 1$, A\* graph search with ties broken by earliest insertion returns a plan of cost $7$
for every allowance of at least $3$ removals, with reopening and without. -/
example : (∃ sol : (reopenFamily 1).Solution (reopenFamily 1).initial, sol.1.cost = 7 ∧
      ∀ fuel ≥ 3,
        bestFirst (reopenFamily 1) (fun s _ g => g + reopenHeuristic 1 s) (.graph true) fuel =
          .success sol.1 sol.1.cost) ∧
    ∃ sol : (reopenFamily 1).Solution (reopenFamily 1).initial, sol.1.cost = 7 ∧
      ∀ fuel ≥ 3,
        bestFirst (reopenFamily 1) (fun s _ g => g + reopenHeuristic 1 s) (.graph false) fuel =
          .success sol.1 sol.1.cost := by
  obtain ⟨-, sol, hc, h⟩ := bestFirst_reopen 1 le_rfl
  obtain ⟨-, sol', hc', h'⟩ := bestFirst_noReopen 1 le_rfl
  rw [(reopenFamily_facts 1).2.2.2] at hc
  refine ⟨⟨sol, ?_, h⟩, ⟨sol', by rw [hc']; norm_num, h'⟩⟩
  have : ((sol.1.cost : ℝ≥0) : ℝ≥0∞) = ((7 : ℝ≥0) : ℝ≥0∞) := by rw [hc]; norm_num
  exact ENNReal.coe_injective this

/-- For $m = 10$, best-first graph search with the heuristic $0$, without reopening and with ties
broken by earliest insertion, has spent an allowance of $11$ removals with a nonempty frontier. -/
example : bestFirst (reopenFamily 10) (fun _ _ g => g) (.graph false) 11 = .exhausted :=
  (bestFirst_zeroHeuristic 10 (by norm_num) false).1 11 (by norm_num)

end Cslib.Planning.AStarReopening
