/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimumLinearArrangement
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Exact full and partial states, a suboptimal order, and degenerate inputs. -/

namespace SimpleGraph.MinLATests

open MinLA Finset

private abbrev star := starGraph (0 : Fin 4)
private def vs : List (Fin 4) := [0,1,2,3]

-- Cost at the singleton center is three (not the zero cost of its induced graph).
-- The full set of leaves costs 1+2+3, although no two leaves are adjacent.
example : (solvePrefix star vs {0}).1 = 3 ∧ (solvePrefix star vs {1,2,3}).1 = 6 := by decide

-- The reconstructed star order has prefix cuts 1,2,1,0. Their sum is 4, not
-- the maximum cut 2. The order with the center first has cost 3+2+1 = 6.
example : solvePrefix star vs univ = (4, [3,2,0,1]) ∧ prefixCost star vs = 6 ∧
    Cslib.Algorithms.Lean.MaxCut.cutCount star
      (fun v => decide (v ∈ ({3,2} : Finset (Fin 4)))) = 2 := by decide

example : IsLeast {z : ℤ | ∃ π : Fin 4 ≃ Fin 4, star.linearArrangementCost π = z} 4 := by
  have h := (minimumLinearArrangement_spec star vs (by decide)).2
  rw [show (solvePrefix star vs univ).1 = 4 by decide] at h
  exact h

-- The cut of an empty graph is zero for every prefix. Repeated input vertices
-- may repeat table keys, but do not appear twice in the recovered layout.
example : solvePrefix (⊥ : SimpleGraph (Fin 2)) [0,0,1] univ = (0, [1,0]) := by decide
example : solvePrefix (⊥ : SimpleGraph (Fin 0)) [] univ = (0, []) := by decide

-- In a disconnected graph, placing an isolated vertex between two adjacent ones
-- needlessly stretches their edge. The subset DP avoids that extra unit of cost.
private def oneEdge : SimpleGraph (Fin 3) := fromRel (fun a b => a = 0 ∧ b = 2)
private instance : DecidableRel oneEdge.Adj := fun x y =>
  decidable_of_iff _ (fromRel_adj _ x y).symm
example : prefixCost oneEdge [0,1,2] = 2 ∧ (solvePrefix oneEdge [0,1,2] univ).1 = 1 := by decide

-- A missing nonempty key gives the same default value as the genuine empty optimum.
-- Coverage of S is necessary: the actual singleton-center prefix costs three.
example : solvePrefix star [1] {0} = (0, []) ∧ prefixCost star [0] = 3 := by decide

-- The low-level layer builder accepts arbitrary key lists. Without predecessor keys,
-- even a covered full-set row need not contain a permutation of the vertices.
example : readRow univ (layers star vs [univ] 4) = (0, [0]) := by decide

end SimpleGraph.MinLATests
