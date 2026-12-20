/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaxKCutMemNP

/-!
# Tests for the MAXIMUM k-CUT verifier

The chosen edges may appear in a different order but must be distinct and present in the input.
The zero-color case distinguishes an empty graph from a graph with an isolated vertex.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxKCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxKCut

example : maxKCutDec ∈ Cslib.Complexity.NP := maxKCut_mem_NP

-- Two edges of a triangle cross a two-part cut. The certificate gives them in reverse order.
private def triangle := bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2, 2) : MaxKCutInstance)

private def witness (edges colors : List (ℕ × ℕ)) :=
  bitEncode (edges, ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ)), colors)

example : verify (triangle, witness [(1, 2), (0, 1)] [(1, 0), (0, 1)]) = true := by
  decide +kernel

-- Neither duplicating a crossing edge nor using an unlisted orientation suffices.
example : verify (triangle, witness [(0, 1), (0, 1)] [(0, 1), (0, 1)]) = false := by
  decide +kernel

example : verify (triangle, witness [(1, 0), (1, 2)] [(1, 0), (1, 0)]) = false := by
  decide +kernel

-- The selected edges must agree on the color of their shared vertex.
example : verify (triangle, witness [(0, 1), (1, 2)] [(0, 1), (0, 1)]) = false := by
  decide +kernel

-- Zero parts are allowed exactly when there are no vertices, even if no edges are needed.
example : verify (bitEncode ((0, [], 0, 0) : MaxKCutInstance), [false, false]) = true := by
  decide +kernel

example : verify (bitEncode ((1, [], 0, 0) : MaxKCutInstance), [false, false]) = false := by
  decide +kernel

-- The edge (0, 2) uses the noncanonical code [false] for 2. Copying its frame works.
private def edge := delimit (delimit [] ++ [false])

example : verify (delimit (bitEncode (3 : ℕ)) ++ (delimit edge ++ bitEncode ((2, 1) : ℕ × ℕ)),
    delimit edge ++ bitEncode (([(0, 1)], [(0, 1)]) : List (ℕ × ℕ) × List (ℕ × ℕ))) = true := by
  decide +kernel

example : verify ([true], [false, false]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MaxKCutMemNP
