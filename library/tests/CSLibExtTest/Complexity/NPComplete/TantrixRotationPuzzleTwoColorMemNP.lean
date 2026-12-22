/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP

/-! # Two-color Tantrix: verifier tests -/

namespace CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

example : twoColorDec ∈ Cslib.Complexity.NP := twoColor_mem_NP

example : verify ([], []) = true := by decide
example : verify ([true], []) = false := by decide
example : verify ([], [false]) = false := by decide

-- Edge 1 of the left tile meets edge 4 of the right tile. One turn changes blue to red.
private def neighbors : TantrixRotationPuzzleInstance :=
  [((0, 0), [2, 2, 0, 0, 0, 0]), ((1, 0), [0, 0, 0, 0, 0, 0])]

example : verify (bitEncode neighbors, bitEncode ([0, 0] : List ℕ)) = false := by
  decide +kernel

example : verify (bitEncode neighbors, bitEncode ([1, 0] : List ℕ)) = true := by
  decide +kernel

-- The two payloads for 2 must give the same position, despite the implicit top bit.
example : distinct (delimit (delimit (delimit [false])) ++
    delimit (delimit (delimit [false, true]))) = false := by
  decide +kernel

-- Six red edges are allowed, but five are not.
example : legal (bitEncode (((0, 0), [0, 0, 0, 0, 0]) : (ℕ × ℕ) × List ℕ)) = false := by
  decide +kernel

#print axioms twoColor_mem_NP

end CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP
