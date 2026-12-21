/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeMemNP

/-!
# Tests for 3-colorability at diameter at most three

Exercise the verifier at the diameter cutoff, including a forged vertex enumeration.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityDiameterThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree

example : threeColorabilityDiameterThreeDec ∈ Cslib.Complexity.NP :=
  threeColorabilityDiameterThree_mem_NP

private def witness (cs : List (ℕ × ℕ)) (positiveVertices : List ℕ) : List Bool :=
  delimit (bitEncode cs) ++ bitEncode positiveVertices

-- The path on four vertices has diameter exactly three, with the middle edge reversed.
private def pathFour : ThreeColorabilityDiameterThreeInstance := (4, [(0, 1), (2, 1), (2, 3)])

example : verify (bitEncode pathFour, witness [(0, 1), (0, 1), (0, 1)] [1, 2, 3]) = true := by
  decide +kernel

-- Even with the correct count, a repeated vertex cannot stand in for the last vertex.
example : verify (bitEncode pathFour, witness [(0, 1), (0, 1), (0, 1)] [1, 2, 2]) = false := by
  decide +kernel

-- Extending the path preserves the colouring but makes the endpoints too far apart.
private def pathFive : ThreeColorabilityDiameterThreeInstance :=
  (5, [(0, 1), (2, 1), (2, 3), (4, 3)])

example : verify (bitEncode pathFive,
    witness [(0, 1), (0, 1), (0, 1), (0, 1)] [1, 2, 3, 4]) = false := by
  decide +kernel

-- A noncanonical vertex count: the missing leading bit in `[false]` gives two vertices.
example : verify (delimit [false] ++ bitEncode ([(0, 1)] : List (ℕ × ℕ)),
    witness [(0, 1)] [1]) = true := by decide

-- The diameter bound does not excuse equal colours at the ends of an edge.
example : verify (bitEncode ((2, [(0, 1)]) : ThreeColorabilityDiameterThreeInstance),
    witness [(0, 0)] [1]) = false := by decide

-- The singleton needs no edges; the empty graph and an incomplete input frame fail.
example : verify (bitEncode ((1, []) : ThreeColorabilityDiameterThreeInstance),
    witness [] []) = true := by decide

example : verify (bitEncode ((0, []) : ThreeColorabilityDiameterThreeInstance),
    witness [] []) = false := by decide

example : verify ([true], witness [] []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityDiameterThreeMemNP
