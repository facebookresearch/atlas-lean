/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.AbstractionHeuristics
import Mathlib.Tactic.NormNum

/-!
# Tests for distances in an abstraction as heuristics

The examples compute distances on the line and on the grid with rook moves, compare the plain
and the cost-shared sums of the coordinate distances with the distance on the grid with king
moves, and check that a problem is an abstraction of itself with the step costs as charges, so
that the heuristic is then at most the distance. Every hypothesis is proved.
-/

open scoped NNReal ENNReal

namespace Cslib.Planning.AbstractionHeuristics

open Cslib.Planning.DeterministicSearch

/-- On the line with steps of cost $1$, the distance from $-4$ to $0$ is $4$; with steps of cost
$1/2$, the distance from $3$ is $3/2$. -/
example : (lineProblem 1).optimalCost (-4) = 4 ∧
    (lineProblem (1 / 2)).optimalCost 3 = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨?_, ?_⟩
  · rw [grid_rook_and_king.1]
    norm_num
  · rw [grid_rook_and_king.1]
    norm_num

/-- With rook moves, the distance from $(2, -3)$ to the origin is $5$. -/
example : (gridProblem rookMoves).optimalCost (2, -3) = 5 := by
  rw [← grid_rook_and_king.2.1.2.2 2 (-3), grid_rook_and_king.1, grid_rook_and_king.1]
  norm_num

/-- With king moves, the plain sum of the coordinate distances at $(3, 3)$, $6$, is larger than
the distance, $3$; the cost-shared sum at $(3, 1)$, $2$, is smaller than the distance, $3$. -/
example : (gridProblem kingMoves).optimalCost (3, 3) <
      (lineProblem 1).optimalCost 3 + (lineProblem 1).optimalCost 3 ∧
    (lineProblem (1 / 2)).optimalCost 3 + (lineProblem (1 / 2)).optimalCost 1 <
      (gridProblem kingMoves).optimalCost (3, 1) := by
  obtain ⟨-, -, ⟨-, -, h33, h6⟩, ⟨-, -, h2, -, h31⟩⟩ := grid_rook_and_king
  rw [h33, h6, h2, h31]
  norm_num

/-- The line with steps of cost $1$ is an abstraction of itself with charge $1$, and its
heuristic is then at most the distance. -/
example : IsAbstraction (lineProblem 1) (lineProblem 1) id (fun _ _ => 1) ∧
    ∀ x, (lineProblem 1).optimalCost (id x) ≤ (lineProblem 1).optimalCost x := by
  have h : IsAbstraction (lineProblem 1) (lineProblem 1) id (fun _ _ => 1) :=
    ⟨fun _ hs => hs, fun s a => ⟨.cons a (.nil _), rfl, by simp [Problem.Plan.cost]⟩⟩
  exact ⟨h, (abstraction_admissible_consistent h fun _ _ => le_rfl).2.2⟩

end Cslib.Planning.AbstractionHeuristics
