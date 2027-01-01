/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction to MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4

The map keeps the graph of a CONNECTED DOMINATING SET instance on `n` vertices and turns its bound
`K` into `n - K`, with exceptions for `K = n`, for one vertex and for bounds out of range.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourHardness

open MetaMathlibExt.Complexity.NPComplete MaximumLeafSpanningTreePlanarMaxDegreeFour
open ConnectedDominatingSet (ConnectedDominatingSetFeasible)
open MaximumLeafSpanningTree (MaximumLeafSpanningTreeFeasible)
open Cslib.Complexity

-- A path on three vertices: one inner vertex, two leaves.
example : toLeaves (3, [(0, 1), (1, 2)], 1) = (3, [(0, 1), (1, 2)], 2) := by decide

-- All vertices may be chosen, but one of them can always be left out.
example : toLeaves (3, [(0, 1), (1, 2)], 3) = (3, [(0, 1), (1, 2)], 1) := by decide

-- A single vertex is dominated by itself, but a spanning tree with a leaf needs an edge.
example : toLeaves (1, [], 1) = (2, [(0, 1)], 1) := by decide

-- Bounds out of range are mapped to a malformed instance.
example : toLeaves (3, [(0, 1), (1, 2)], 0) = (0, [], 0) := by decide

example : toLeaves (3, [(0, 1), (1, 2)], 4) = (0, [], 0) := by decide

-- The path on three vertices has a spanning tree with two leaves.
example : MaximumLeafSpanningTreeFeasible (3, [(0, 1), (1, 2)], 2) :=
  (feasible_iff (by decide) (by decide)).2
    (feasible_of_star (v := 1) (by decide) (by simp [Fin.forall_fin_succ, adj_iff]))

-- Two vertices without an edge have no spanning tree and no connected dominating set.
example : ¬MaximumLeafSpanningTreeFeasible (2, [], 1) := by
  rintro ⟨T, hT, -, hlen, -⟩
  simp [List.sublist_nil.1 hT] at hlen

example : NPHard maximumLeafSpanningTreePlanarMaxDegreeFourDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_maximumLeafSpanningTreePlanarMaxDegreeFour

end CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourHardness
