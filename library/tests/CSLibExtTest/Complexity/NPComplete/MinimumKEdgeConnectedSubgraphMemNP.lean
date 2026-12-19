/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph

example : minimumKEdgeConnectedSubgraphDec ∈ Cslib.Complexity.NP :=
  minimumKEdgeConnectedSubgraph_mem_NP

/-- The two ways round a triangle certify connectivity two, even when some steps run
opposite to the orientations in the edge list. -/
example : valid (3, [(0, 1), (1, 2), (2, 0)], 2, 3)
    ([(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 2), (2, 0)],
      [(0, []), (1, [(0, [(0, 1)]), (1, [(0, 2), (2, 1)])]),
       (2, [(0, [(0, 2)]), (1, [(0, 1), (1, 2)])])]) := by
  unfold valid fan route indexed unordered
  decide

/-- Distinct routes cannot share an edge even if they traverse it in opposite directions. -/
example : ¬ fan [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] 2 3
    [(0, [(0, 1), (1, 2), (2, 3)]), (1, [(0, 2), (2, 1), (1, 3)])] := by
  unfold fan route indexed unordered
  decide

/-- Repeating a route label cannot compensate for an omitted one. -/
example : ¬ indexed 2 ([(0, []), (0, [])] : Routes) := by
  unfold indexed
  decide

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
