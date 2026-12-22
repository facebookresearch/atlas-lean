/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AkariMemNP

/-! # Akari certificate and decision problem tests -/

open MetaMathlibExt.Complexity.NPComplete.Akari MetaMathlibExt.BitstringEncoding

example : akariDec ∈ Cslib.Complexity.NP := akari_mem_NP

-- A numbered wall needs both bulbs and blocks their line of sight. Repeating one of
-- the positions does not change the set of bulbs.
example : akariDec (bitEncode ([[0, 4, 0]] : AkariInstance)) = true := by
  simp only [akariDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply sound (js := [0, 1, 2, 3]) (l := [(0, 0), (0, 2), (0, 0)])
  unfold Passes WellFormed Covers Placed Sees
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- No second neighbour can be manufactured by repeating a position.
example : neighbours [(0, 1), (0, 1)] 0 0 = 1 := by decide

-- Without a wall the bulbs see each other along the column.
example : Sees [[0], [0], [0]] [0, 1, 2, 3] (0, 0) 2 0 := by unfold Sees; decide

-- Omitting an intermediate row from the scan cannot pass the coverage test.
example : ¬Covers [[0], [1], [0]] [0, 2, 3] := by unfold Covers; decide

example : akariDec (bitEncode ([[0], []] : AkariInstance)) = false := by
  simp [akariDec, bitDecode_bitEncode, WellFormed]

example : akariDec [true] = false := rfl

#print axioms akari_mem_NP
