/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.InflatedHeuristic
import Mathlib.Tactic

/-!
# A heuristic that overestimates by a factor w: tests

The problem of the lower bound with `w = 2`, `η = 1/4` and `c = 3/2`: from the start, a direct
step of cost `3/2` to the goal, or a step of cost `1/4` and a step of cost `3/4`. The optimal cost
is `1`, the heuristic `3/4` at the middle state and `0` elsewhere is admissible, and the search
with twice the heuristic returns the direct step, of cost `3/2`, within the bound `2`.
-/

namespace CSLibExtTest.Planning.InflatedHeuristicTests

open Cslib.Planning.DeterministicSearch Cslib.Planning.DeterministicSearch.InflatedHeuristic
open scoped NNReal ENNReal

-- The numbers of the example, compared in the real numbers.
private theorem h1c : (1 : ℝ≥0) ≤ 3 / 2 := by rw [← NNReal.coe_le_coe]; norm_num
private theorem hη0 : (0 : ℝ≥0) < 1 / 4 := by rw [← NNReal.coe_lt_coe]; norm_num
private theorem hη1 : (1 / 4 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
private theorem hcw2 : (3 / 2 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; norm_num

-- The condition `c < η + w (1 - η)` for these numbers: `3/2 < 1/4 + 2 · 3/4`.
private theorem hcw : (3 / 2 : ℝ≥0) < 1 / 4 + 2 * (1 - 1 / 4) := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hη1.le]
  norm_num

-- The facts of the explicit example.
private theorem facts :
    (∃ ε : ℝ≥0, 0 < ε ∧ ∀ s (a : (trapProblem (3 / 2) (1 / 4)).Action s),
      ε ≤ (trapProblem (3 / 2) (1 / 4)).stepCost s a) ∧
    (∀ s, (trapHeuristic (1 / 4) s : ℝ≥0∞) ≤ (trapProblem (3 / 2) (1 / 4)).optimalCost s) ∧
    (trapProblem (3 / 2) (1 / 4)).optimalCost (trapProblem (3 / 2) (1 / 4)).initial = 1 ∧
    ∀ fuel ≥ 2, aStarTree (trapProblem (3 / 2) (1 / 4)) (fun s => 2 * trapHeuristic (1 / 4) s)
      fuel = .success (.cons (0 : Fin 2) (.nil _)) (3 / 2) :=
  aStarTree_trapProblem h1c hη0 hη1 hcw

-- The search with twice the heuristic returns the direct step, of cost `3/2`.
example (fuel : ℕ) (hfuel : 2 ≤ fuel) :
    aStarTree (trapProblem (3 / 2) (1 / 4)) (fun s => 2 * trapHeuristic (1 / 4) s) fuel =
      .success (.cons (0 : Fin 2) (.nil _)) (3 / 2) :=
  facts.2.2.2 fuel hfuel

-- The optimal cost is `1`.
example : (trapProblem (3 / 2) (1 / 4)).optimalCost (trapProblem (3 / 2) (1 / 4)).initial = 1 :=
  facts.2.2.1

-- The general bound on the same problem: a solution of cost at most `2 C* = 2`.
example : ∃ sol : (trapProblem (3 / 2) (1 / 4)).Solution (trapProblem (3 / 2) (1 / 4)).initial,
    (sol.1.cost : ℝ≥0∞) ≤ 2 ∧ ∃ N : ℕ, ∀ fuel ≥ N,
      aStarTree (trapProblem (3 / 2) (1 / 4)) (fun s => 2 * trapHeuristic (1 / 4) s) fuel =
        .success sol.1 sol.1.cost := by
  obtain ⟨ε, hε, hcost⟩ := facts.1
  obtain ⟨sol, hsc, hrun⟩ := aStarTree_mul_cost_le _ hε hcost ⟨⟨.cons (0 : Fin 2) (.nil _), rfl⟩⟩
    _ facts.2.1 (by rw [← NNReal.coe_le_coe]; norm_num : (1 : ℝ≥0) ≤ 2)
  refine ⟨sol, ?_, hrun⟩
  rw [facts.2.2.1, mul_one] at hsc
  exact_mod_cast hsc

-- The lower bound for `c = 3/2 < w = 2`.
example : ∃ η : ℝ≥0, 0 < η ∧ η < 1 ∧
    (∃ ε : ℝ≥0, 0 < ε ∧
      ∀ s (a : (trapProblem (3 / 2) η).Action s), ε ≤ (trapProblem (3 / 2) η).stepCost s a) ∧
    (∀ s, (trapHeuristic η s : ℝ≥0∞) ≤ (trapProblem (3 / 2) η).optimalCost s) ∧
    (trapProblem (3 / 2) η).optimalCost (trapProblem (3 / 2) η).initial = 1 ∧
    ∀ fuel ≥ 2, aStarTree (trapProblem (3 / 2) η) (fun s => 2 * trapHeuristic η s) fuel =
      .success (.cons (0 : Fin 2) (.nil _)) (3 / 2) :=
  exists_aStarTree_mul_cost_eq h1c hcw2

end CSLibExtTest.Planning.InflatedHeuristicTests
