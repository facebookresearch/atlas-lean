/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesMemNP

/-!
# Tests for the weighted tree cut verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

-- Order 2, 0, 1. Both edges cross the first cut, in opposite orientations.
private def edges : List Edge := [((2, 0), 5), ((1, 2), 3)]
private def order : List ℕ := [2, 0, 1]
-- The distances from the vertex 0.
private def ranks : List ℕ := [0, 2, 1]

example : cut order edges 0 = 8 := by decide

-- The second cut no longer crosses the first edge.
example : cut order edges 1 = 3 := by decide

example : check ((3, edges, 8), order, ranks) = true := by decide

-- The right contributions but a bound smaller by one.
example : check ((3, edges, 7), order, ranks) = false := by decide

-- A repeated vertex cannot stand in for the missing one, even with the right number of entries.
example : check ((3, edges, 8), [2, 0, 0], ranks) = false := by decide

-- Equal ranks do not show that the graph is connected.
example : check ((3, edges, 8), order, [0, 0, 0]) = false := by decide

-- An edge listed in both orientations is rejected, although the list has two entries.
example : check ((3, [((0, 1), 1), ((1, 0), 1)], 8), order, ranks) = false := by decide

example : minimumCutLinearArrangementWeightedTreesDec ∈ Cslib.Complexity.NP :=
  minimumCutLinearArrangementWeightedTrees_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
