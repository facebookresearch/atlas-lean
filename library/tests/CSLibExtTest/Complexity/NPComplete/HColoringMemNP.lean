/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HColoringMemNP

/-!
# Tests of the H-COLORING verifier

The pattern consists of a triangle and an isolated vertex. A proper four-coloring need not
respect its edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HColoring

open MetaMathlibExt.BitstringEncoding

private def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

private def pathBits := bitEncode ((3, [(0, 1), (1, 2)]) : HColoringInstance)

-- The second color pair is the reverse of a listed edge.
example : verify 4 triangle (pathBits, bitEncode [(0, 1), (1, 0)]) = true := by decide

-- Distinct in-range colors are not enough: color 3 has no neighbors.
example : verify 4 triangle (pathBits, bitEncode [(0, 1), (1, 3)]) = false := by decide

-- Both pairs are pattern edges but disagree on the middle vertex.
example : verify 4 triangle (pathBits, bitEncode [(0, 1), (2, 0)]) = false := by decide

-- An edgeless source needs no certificate bits, regardless of the number of vertices.
example : verify 4 triangle (bitEncode ((1000000, []) : HColoringInstance), []) = true := by
  decide

-- The noncanonical count field `[false]` decodes to two vertices.
example : verify 4 triangle (delimit [false] ++ bitEncode [(0, 1)], bitEncode [(2, 0)]) = true := by
  decide

-- Listing both orientations is malformed even with consistent colors.
example : verify 4 triangle (bitEncode ((2, [(0, 1), (1, 0)]) : HColoringInstance),
    bitEncode [(0, 1), (1, 0)]) = false := by decide

-- Reject an incomplete input frame and an incomplete certificate frame.
example : verify 4 triangle ([true], []) = false := by decide
example : verify 4 triangle (pathBits, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.HColoring
