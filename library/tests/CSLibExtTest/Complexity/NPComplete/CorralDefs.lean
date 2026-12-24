/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CorralDefs

/-!
# Tests for the CORRAL (BAG) definitions

1. The size of a grid and the numbers in its squares.
2. Well-formedness: a grid with equally long nonempty rows is well formed, a ragged grid is not.
3. The loop around the single square of a `1 × 1` grid is a cycle; the square is inside it and sees
   one square, so the grid with the number `1` is a yes-instance.
-/

open MetaMathlibExt.Complexity.NPComplete.Corral SimpleGraph

namespace CSLibExtTest.Complexity.NPComplete.CorralDefs

-- 1. A `2 × 2` grid with the numbers `2` and `1`.
example : rows [[0, 2], [1, 0]] = 2 ∧ cols [[0, 2], [1, 0]] = 2 ∧
    number [[0, 2], [1, 0]] 0 1 = 2 ∧ number [[0, 2], [1, 0]] 1 1 = 0 := by
  decide

-- 2. Well-formedness.
example : WellFormed [[0, 2], [1, 0]] := by
  unfold WellFormed
  decide

example : ¬ WellFormed [[0, 2], [1]] := by
  unfold WellFormed
  decide

-- 3. The loop around the square of the `1 × 1` grid with the number `1`.
example : CorralFeasible [[1]] := by
  let l : (Lines [[1]]).Walk (0, 0) (0, 0) :=
    .cons (v := (0, 1)) (by simp only [Lines, boxProd_adj, pathGraph_adj]; decide)
      (.cons (v := (1, 1)) (by simp only [Lines, boxProd_adj, pathGraph_adj]; decide)
      (.cons (v := (1, 0)) (by simp only [Lines, boxProd_adj, pathGraph_adj]; decide)
      (.cons (v := (0, 0)) (by simp only [Lines, boxProd_adj, pathGraph_adj]; decide) .nil)))
  have hl : l.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, nofun, by decide⟩
  have hin : Inside [[1]] l 0 0 := by decide
  have hvis : visible [[1]] l 0 0 = 1 := by decide
  exact ⟨(0, 0), l, hl, fun r hr c hc _ => by
    obtain rfl : r = 0 := by simp [rows] at hr; omega
    obtain rfl : c = 0 := by simp [cols] at hc; omega
    exact ⟨hin, hvis⟩⟩

end CSLibExtTest.Complexity.NPComplete.CorralDefs
