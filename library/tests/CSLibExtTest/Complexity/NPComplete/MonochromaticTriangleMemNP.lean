/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MonochromaticTriangleMemNP

/-!
# Tests for the MONOCHROMATIC TRIANGLE verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MonochromaticTriangleMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle

example : monochromaticTriangleDec ∈ Cslib.Complexity.NP := monochromaticTriangle_mem_NP

-- The vertex colors are the vertex labels; the orientation of the middle edge is reversed.
private def triangle : MonochromaticTriangleInstance := (3, [(0, 1), (2, 1), (0, 2)])

private def witness (red blue : Arcs) : List Bool :=
  delimit (bitEncode triangle.2) ++ bitEncode (red, blue)

-- A red edge and a blue path cover the triangle.
example : verify (bitEncode triangle,
    witness [(0, 1), (1, 0)] [(1, 2), (2, 1), (0, 2), (2, 0)]) = true := by decide

-- One orientation is missing: the red list cannot cover the first edge.
example : verify (bitEncode triangle,
    witness [(0, 1)] [(1, 2), (2, 1), (0, 2), (2, 0)]) = false := by decide

-- The blue list contains a shortcut, even though every edge is covered.
example : verify (bitEncode triangle,
    witness [] [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]) = false := by decide

-- Empty lists suffice even when the vertex set is empty.
example : verify (bitEncode ((0, []) : MonochromaticTriangleInstance),
    delimit [] ++ bitEncode (([], []) : Arcs × Arcs)) = true := by decide

-- The input uses the noncanonical payload `[false]` for vertex 2, the witness uses `[false, true]`.
example : verify (delimit (bitEncode (3 : ℕ)) ++ delimit (delimit [] ++ [false]),
    delimit (bitEncode ([(0, 2)] : Arcs)) ++ bitEncode (([(2, 0), (0, 2)], []) : Arcs × Arcs)) =
    true := by decide

-- Both orientations in the input are malformed, even with a valid triangle-free cover.
example : verify (bitEncode ((2, [(0, 1), (1, 0)]) : MonochromaticTriangleInstance),
    delimit (bitEncode ([(0, 1), (1, 0)] : Arcs)) ++
      bitEncode (([(0, 1), (1, 0)], []) : Arcs × Arcs)) = false := by decide

-- An undecodable input and an incomplete certificate are both rejected.
example : verify ([true], witness [] []) = false := by decide
example : verify (bitEncode triangle, delimit (bitEncode triangle.2) ++ [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.MonochromaticTriangleMemNP
