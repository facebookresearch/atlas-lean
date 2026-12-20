/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HarmoniousColoringMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership

/-!
# HARMONIOUS COLORING belongs to NP: tests

The verifier of the membership proof on encoded instances: the triangle `0 1 2` with the pendant
edge `23`, written as the edges `10`, `21`, `02` and `32`. Four colors pass. Three colors fail in
two ways: the color pair of one edge is that of another one reversed, or the same. Color pairs that
give a vertex two colors fail. With no vertices, the GRAPH COLORING check passes for `K = 0`,
which the verifier rejects.
-/

namespace CSLibExtTest.Complexity.NPComplete.HarmoniousColoringMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

-- The triangle `0 1 2` and the pendant edge `23`, with `K` colors.
local notation "pendantTriangle " K =>
  ((4, [(1, 0), (2, 1), (0, 2), (3, 2)], K) : HarmoniousColoringInstance)

-- The colors `0, 1, 2, 3` of the vertices `0, 1, 2, 3` give the four edges four color pairs.
example : verify (bitEncode (pendantTriangle 4),
    bitEncode [(1, 0), (2, 1), (0, 2), (3, 2)]) = true := by
  decide

-- The colors `0, 1, 2, 1` form a proper coloring, and the edges `21` and `32` get the color pairs
-- `(2, 1)` and `(1, 2)`.
example : verify (bitEncode (pendantTriangle 3),
    bitEncode [(1, 0), (2, 1), (0, 2), (1, 2)]) = false := by
  decide

-- The colors `0, 1, 2, 0` form a proper coloring, and the edges `02` and `32` both get the color
-- pair `(0, 2)`.
example : verify (bitEncode (pendantTriangle 3),
    bitEncode [(1, 0), (2, 1), (0, 2), (0, 2)]) = false := by
  decide

-- The pairs `(0, 2)` and `(3, 1)` give the vertex `2` the colors `2` and `1`.
example : verify (bitEncode (pendantTriangle 4),
    bitEncode [(1, 0), (2, 1), (0, 2), (3, 1)]) = false := by
  decide

-- No vertices, no edges and `K = 0`: the empty certificate passes the GRAPH COLORING check, but
-- the instance is malformed.
example : GraphColoring.Verification.gcCheck
      (bitEncode ((0, [], 0) : HarmoniousColoringInstance)) (bitEncode ([] : List (ℕ × ℕ))) = true ∧
    verify (bitEncode ((0, [], 0) : HarmoniousColoringInstance),
      bitEncode ([] : List (ℕ × ℕ))) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.HarmoniousColoringMemNP
