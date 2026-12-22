/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumUltrametricTreeHardness

/-!
# Tests for the reduction from SAT to MINIMUM ULTRAMETRIC TREE
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumUltrametricTreeHardness

open MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques (PartitionIntoCliquesFeasible)

-- One edge on three vertices: the fourth species is at dissimilarity `4` from every vertex, and
-- the bound is `3 + 5`.
example : toTree (3, [(0, 1)], 3) =
    ([[0, 2, 4, 4], [2, 0, 4, 4], [4, 4, 0, 4], [4, 4, 4, 0]], 8) := by
  decide

-- A bound other than `3`, a repeated edge in either orientation, a loop, an endpoint out of
-- range, fewer than three vertices, and more than `2 |E| + 3` vertices give the malformed
-- instance with no species.
example : toTree (3, [(0, 1)], 2) = ([], 0) := by decide
example : toTree (3, [(0, 1), (1, 0)], 3) = ([], 0) := by decide
example : toTree (3, [(1, 1)], 3) = ([], 0) := by decide
example : toTree (3, [(0, 3)], 3) = ([], 0) := by decide
example : toTree (2, [(0, 1)], 3) = ([], 0) := by decide
example : toTree (6, [(0, 1)], 3) = ([], 0) := by decide

-- Three vertices and no edge split into three singleton cliques, so the tree exists.
example : MinimumUltrametricTreeFeasible (rows 3 [], 3 + 5) :=
  tree_of_feasible (by norm_num) ⟨3, le_rfl, id, fun _ => SimpleGraph.IsClique.of_subsingleton
    fun _ ha _ hb => ha.trans hb.symm⟩

-- Four vertices on no edge do not split into three cliques.
example : ¬ PartitionIntoCliquesFeasible (4, [], 3) := not_feasible_of_large (by norm_num)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumUltrametricTreeDec :=
  satDec_polyManyOneRed_minimumUltrametricTree

end CSLibExtTest.Complexity.NPComplete.MinimumUltrametricTreeHardness
