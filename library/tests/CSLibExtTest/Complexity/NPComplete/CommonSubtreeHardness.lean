/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CommonSubtreeHardness
import CSLibExt.Complexity.NPComplete.CommonSubtreeMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests of the reduction to COMMON SUBTREE -/

namespace MetaMathlibExt.Complexity.NPComplete.CommonSubtree

open Cslib.Complexity

-- Together with membership in NP, the reduction gives NP-completeness.
example : NPComplete commonSubtreeDec :=
  ⟨commonSubtree_mem_NP, .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_commonSubtree⟩

-- The path of the base tree, the leaves of the two vertices and the leaves at `0`.
example : base 2 3 =
    (9, [(0, 1), (1, 2), (2, 3)] ++ [(1, 4), (2, 5)] ++ [(0, 6), (0, 7), (0, 8)]) := by decide

-- The fork of the edge `(0, 1)` has centre `3`. Its upper arm lacks the leaf at `4`, which stands
-- for vertex `0`, and its lower arm lacks the leaf at `1`, which stands for vertex `1`.
example : fork 2 3 0 1 =
    (14, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)] ++ [(3, 7), (5, 8)] ++
      [(2, 9), (3, 10)] ++ [(3, 11), (3, 12), (3, 13)]) := by decide

-- The graph without vertices has the empty independent set and no other.
example : CommonSubtreeFeasible (target 0 0 []) := feasible_of_indep (S := ∅) rfl (by simp)

example : ¬CommonSubtreeFeasible (target 0 1 []) := fun h => by
  obtain ⟨S, hS, -⟩ := indep_of_feasible h
  simp [Finset.eq_empty_of_isEmpty S] at hS

-- One endpoint of an edge is independent, both are not.
example : CommonSubtreeFeasible (target 2 1 [(0, 1)]) :=
  feasible_of_indep (S := {0}) rfl (by decide)

example : ¬CommonSubtreeFeasible (target 2 2 [(0, 1)]) := fun h => by
  have := indep_of_feasible h
  revert this
  decide

-- The two ends of a path with three vertices are independent.
example : CommonSubtreeFeasible (target 3 2 [(0, 1), (1, 2)]) :=
  feasible_of_indep (S := {0, 2}) rfl (by decide)

end MetaMathlibExt.Complexity.NPComplete.CommonSubtree
