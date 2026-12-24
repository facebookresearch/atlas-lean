/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ZeigerMemNP

/-!
# ZEIGER verifier tests

The two cells seen from the leftmost cell have equal values. They contribute one distinct
value, not two. The tests also cover a spurious list entry, an empty ray, repeated numbers
encoded in two ways, a ragged grid and an incomplete frame.
-/

namespace CSLibExtTest.Complexity.NPComplete.ZeigerMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.Zeiger
open Computability

private def row : ZeigerInstance := [[(1, 1), (3, 0), (3, 1)]]

private def witness (first : List ℕ) :=
  pack (pack (axisOf 1) (axisOf 3)) (pack (encodeNat 4)
    (bitEncode [[(1, first), (1, [1]), (1, [1])]]))

example : verifyGrid (bitEncode row, witness [1]) = true := by decide +kernel

example : verifyGrid (bitEncode row, witness [2]) = false := by decide +kernel

example : verifyGrid (bitEncode ([[(3, 1), (3, 0), (3, 1)]] : ZeigerInstance),
    witness [1]) = false := by decide +kernel

-- A vertical solution: both end cells see two distinct values, the middle one sees only 2.
private def column : ZeigerInstance := [[(2, 2)], [(0, 0)], [(0, 2)]]

example : verifyGrid (bitEncode column, pack (pack (axisOf 3) (axisOf 1)) (pack (encodeNat 4)
    (bitEncode [[(2, [1, 2])], [(1, [2])], [(2, [1, 2])]]))) = true := by decide +kernel

-- Both payloads decode as 2. Comparing the raw bits would miss the repetition.
example : ordered (encodeNat 4) (delimit [false] ++ delimit [false, true]) = false := by
  decide +kernel

example : zeigerDec (bitEncode ([[(1, 0)], []] : ZeigerInstance)) = false := by
  simp only [zeigerDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, hr, -⟩, -⟩
  have := hr [] (by simp)
  contradiction

example : zeigerDec [true] = false := by rfl

example : zeigerDec ∈ Cslib.Complexity.NP := zeiger_mem_NP

end CSLibExtTest.Complexity.NPComplete.ZeigerMemNP
