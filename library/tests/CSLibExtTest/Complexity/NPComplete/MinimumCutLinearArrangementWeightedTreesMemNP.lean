/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesMemNP

/-!
# Tests for the weighted tree cut verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

open MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.Karp

-- Order 2, 0, 1. Both edges cross the first cut, in opposite orientations.
private def edges : List Edge := [((2, 0), 5), ((1, 2), 3)]
private def positions := bitEncode ([1, 2, 0] : List ℕ)

example : cut (bitEncode edges) positions (encodeNat 8) [] (encodeSS [5, 3] 8) = true := by
  rw [cut_encode (bitDecode_bitEncode edges)]
  decide

-- The right contributions but a bound smaller by one.
example : cut (bitEncode edges) positions (encodeNat 7) [] (encodeSS [5, 3] 8) ≠ true := by
  rw [Ne, cut_encode (bitDecode_bitEncode edges)]
  decide

-- A correct sum of a falsified list must not pass.
example : cut (bitEncode edges) positions (encodeNat 7) [] (encodeSS [5, 0] 5) ≠ true := by
  rw [Ne, cut_encode (bitDecode_bitEncode edges)]
  decide

-- The second cut no longer crosses the first edge.
example : cut (bitEncode edges) positions (encodeNat 3) (encodeNat 1)
    (encodeSS [0, 3] 3) = true := by
  rw [cut_encode (bitDecode_bitEncode edges)]
  decide

-- A repeated row cannot stand in for the missing cut, even with the right row count.
example : numbering (encodeNat 2) (frames [makeRow positions edges 0, makeRow positions edges 0])
    ≠ true := by
  rw [Ne, numbering_iff (by decide)]
  simp [makeRow, index]

example : minimumCutLinearArrangementWeightedTreesDec ∈ Cslib.Complexity.NP :=
  minimumCutLinearArrangementWeightedTrees_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
