/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeMemNP

/-! # Tests for the two-table FIREFIGHTER certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

example : firefighterMaxDegreeThreeTreeDec ∈ Cslib.Complexity.NP :=
  firefighterMaxDegreeThreeTree_mem_NP

-- No defence is needed on a single vertex.
example : Accepts (1, [], 0, 1) [(0, 0, [], [])] [(0, 0, [], [0])] := by
  simp [Accepts, Edges, Covers, TreeRows, Initial, Step, Finished, Linked]

private def pathRows : Table :=
  [(0, 1, [], [1]), (1, 0, [0], [0, 2]), (2, 1, [0, 1], [1])]

-- Starting in the middle, defending 0 leaves the other endpoint burning.
example : Accepts (3, [(0, 1), (1, 2)], 1, 2) pathRows
    [(0, 0, [], [1]), (1, 0, [0], [1, 2])] := by
  simp [Accepts, pathRows, Edges, Covers, TreeRows, Initial, Step, Finished, Linked]

-- Omitting that endpoint from the trace cannot certify the stricter budget.
example : ¬ Accepts (3, [(0, 1), (1, 2)], 1, 1) pathRows
    [(0, 0, [], [1]), (1, 0, [0], [1])] := by
  simp [Accepts, pathRows, Edges, Covers, TreeRows, Initial, Step, Finished, Linked]

-- A repeated edge can give the right list length, but no certificate works.
example (V R : Table) : ¬ Accepts (3, [(0, 1), (0, 1)], 0, 3) V R := by
  intro h
  have bad : ([(0, 1), (0, 1)] : List (ℕ × ℕ)).Nodup := (sound h).1.1.1
  simp at bad

-- Even with the right number of distinct edges, a star with four leaves fails.
example (V R : Table) : ¬ Accepts (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 0, 5) V R := by
  classical
  intro h
  have bound := (sound h).1.2.2.1 0
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at bound
  apply bound.not_gt
  refine Finset.three_lt_card.mpr ⟨1, ?_, 2, ?_, 3, ?_, 4, ?_, by decide⟩
  all_goals
    rw [SimpleGraph.mem_neighborFinset, ← linked_iff]
    simp [Linked]

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree
