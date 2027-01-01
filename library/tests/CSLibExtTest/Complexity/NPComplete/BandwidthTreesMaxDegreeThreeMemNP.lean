/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeMemNP

/-!
# Tests for BANDWIDTH for trees of maximum degree 3 membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeMemNP

open MetaMathlibExt.Complexity.NPComplete Bandwidth BandwidthTreesMaxDegreeThree

-- The path `0 - 1 - 2` with bound `1`: the ordering `0, 1, 2` and the depths from `0`.
example : check (3, [(0, 1), (1, 2)], 1) ([0, 1, 2], [0, 1, 2]) = true := by
  decide

-- An ordering that lists a vertex twice is rejected.
example : check (3, [(0, 1), (1, 2)], 1) ([0, 0, 2], [0, 1, 2]) = false := by
  decide

-- The ordering `0, 2, 1` puts the ends of the edge `(0, 1)` at distance two, above the bound `1`.
example : check (3, [(0, 1), (1, 2)], 1) ([0, 2, 1], [0, 1, 2]) = false := by
  decide

-- A missing vertex is rejected.
example : check (3, [(0, 1), (1, 2)], 1) ([0, 1], [0, 1]) = false := by
  decide

-- A vertex none of whose neighbours has smaller depth is rejected.
example : check (3, [(0, 1), (1, 2)], 1) ([0, 1, 2], [0, 1, 1]) = false := by
  decide

-- The bound `0` is rejected, as is a bound above the number of vertices.
example : check (3, [(0, 1), (1, 2)], 0) ([0, 1, 2], [0, 1, 2]) = false := by
  decide

example : check (3, [(0, 1), (1, 2)], 4) ([0, 1, 2], [0, 1, 2]) = false := by
  decide

-- With bound `2`, a star with three leaves is accepted and one with four leaves is rejected, in
-- orderings with the ends of every edge at most two apart.
example : check (4, [(0, 1), (0, 2), (0, 3)], 2) ([1, 2, 0, 3], [0, 1, 1, 1]) = true := by
  decide

example : check (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 2) ([1, 2, 0, 3, 4], [0, 1, 1, 1, 1]) =
    false := by
  decide

-- An edge listed in both orientations is rejected.
example : check (3, [(0, 1), (1, 0)], 1) ([0, 1, 2], [0, 1, 2]) = false := by
  decide

-- An edge count other than `n - 1` is rejected: two vertices without an edge.
example : check (2, [], 1) ([0, 1], [0, 1]) = false := by
  decide

-- A single vertex is a tree, accepted with the bound `1`.
example : check (1, [], 1) ([0], [0]) = true := by
  decide

-- An undecodable bit string is a no-instance.
example : bandwidthTreesMaxDegreeThreeDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeMemNP
