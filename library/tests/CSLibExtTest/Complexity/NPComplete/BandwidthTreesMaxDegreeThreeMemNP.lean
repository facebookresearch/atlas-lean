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

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete Bandwidth BandwidthTreesMaxDegreeThree

-- The path `0 - 1 - 2` with bound `1`: identity positions, depths from `0`, and the edges at
-- each vertex, with a proper colouring `0, 1, 0` for the well-formedness part.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)],
      [(0, 0, 1, 0, 0, [(0, 1)]), (1, 1, 2, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 3, 2, 1, [(1, 2)])]) = true := by
  decide

-- The same certificate passes the verifier on the bit-string encodings.
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 1) : BandwidthInstance),
    bitEncode (([(0, 1), (1, 0)],
      [(0, 0, 1, 0, 0, [(0, 1)]), (1, 1, 2, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 3, 2, 1, [(1, 2)])]) : Cert)) = true := by
  decide +kernel

-- On the encodings, a certificate with a repeated position fails the verifier.
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 1) : BandwidthInstance),
    bitEncode (([(0, 1), (1, 0)],
      [(0, 0, 1, 0, 0, [(0, 1)]), (1, 0, 1, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 3, 2, 1, [(1, 2)])]) : Cert)) = false := by
  decide +kernel

-- Two vertices at the same position are rejected.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)],
      [(0, 0, 1, 0, 0, [(0, 1)]), (1, 0, 1, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 3, 2, 1, [(1, 2)])]) = false := by
  decide

-- A stored sum that is not position plus bound is rejected.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)],
      [(0, 0, 2, 0, 0, [(0, 1)]), (1, 1, 2, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 3, 2, 1, [(1, 2)])]) = false := by
  decide

-- Positions `0, 2, 1` put the ends of the edge `(0, 1)` at distance two, above the bound `1`.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)],
      [(0, 0, 1, 0, 0, [(0, 1)]), (1, 2, 3, 1, 0, [(0, 1), (1, 2)]),
        (2, 1, 2, 2, 1, [(1, 2)])]) = false := by
  decide

-- A missing vertex record is rejected.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)],
      [(0, 0, 1, 0, 0, [(0, 1)]), (1, 1, 2, 1, 0, [(0, 1), (1, 2)])]) = false := by
  decide

-- A record whose neighbour does not have smaller depth is rejected.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)],
      [(0, 0, 1, 0, 0, [(0, 1)]), (1, 1, 2, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 3, 1, 1, [(1, 2)])]) = false := by
  decide

-- The bound `0` is rejected, as is a bound above the number of vertices.
example : check (3, [(0, 1), (1, 2)], 0)
    ([(0, 1), (1, 0)],
      [(0, 0, 0, 0, 0, [(0, 1)]), (1, 1, 1, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 2, 2, 1, [(1, 2)])]) = false := by
  decide

example : check (3, [(0, 1), (1, 2)], 4)
    ([(0, 1), (1, 0)],
      [(0, 0, 4, 0, 0, [(0, 1)]), (1, 1, 5, 1, 0, [(0, 1), (1, 2)]),
        (2, 2, 6, 2, 1, [(1, 2)])]) = false := by
  decide

-- A star with four leaves: listing three of the centre's four edges is rejected.
example : check (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 2)
    ([(0, 1), (0, 1), (0, 1), (0, 1)],
      [(0, 2, 4, 0, 0, [(0, 1), (0, 2), (0, 3)]), (1, 0, 2, 1, 0, [(0, 1)]),
        (2, 1, 3, 1, 0, [(0, 2)]), (3, 3, 5, 1, 0, [(0, 3)]), (4, 4, 6, 1, 0, [(0, 4)])]) =
      false := by
  decide

-- An edge count other than `n - 1` is rejected: two vertices without an edge.
example : check (2, [], 1) ([], [(0, 0, 1, 0, 0, []), (1, 1, 2, 1, 0, [])]) = false := by
  decide

-- A single vertex is a tree; its one record is accepted with the bound `1`.
example : check (1, [], 1) ([], [(0, 0, 1, 0, 0, [])]) = true := by
  decide

-- An undecodable bit string is a no-instance.
example : bandwidthTreesMaxDegreeThreeDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeMemNP
