/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceMemNP

/-! Tests of the binary common supersequence certificate and its length bound. -/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

open BitstringEncoding

example : shortestCommonSupersequenceDec ∈ Cslib.Complexity.NP :=
  shortestCommonSupersequence_mem_NP

-- Both orders occur, and the repeated bit is matched across a gap.
private def rows : List (List Bool) := [[false, true], [true, false], [false, false], []]

example : verify (bitEncode (rows, 3), [false, true, false]) := by
  rw [verify_spec (bitDecode_bitEncode (rows, 3))]
  simp [rows]

-- The candidate is long enough to contain all the rows but the bound is too small.
example : ¬verify (bitEncode (rows, 2), [false, true, false]) := by
  rw [verify_spec (bitDecode_bitEncode (rows, 2))]
  simp

-- A single occurrence cannot witness both positions of a repeated bit.
example : ¬verify (bitEncode (rows, 257), [true, false, true]) := by
  rw [verify_spec (bitDecode_bitEncode (rows, 257))]
  simp [rows]
  decide

-- A noncanonical bound still decodes to two. Check it at the exact length threshold.
example : verify (delimit (bitEncode [[false, true]]) ++ [false], [false, true]) := by
  have hd : bitDecode (delimit (bitEncode [[false, true]]) ++ [false]) =
      some ([[false, true]], 2) := by decide
  rw [verify_spec hd]
  simp

-- An empty payload is not a Boolean, even inside two complete list frames.
example : ¬verify (delimit (delimit (delimit [])), []) := by decide

example : verify (bitEncode (([] : List (List Bool)), 0), []) := by
  rw [verify_spec (bitDecode_bitEncode (([] : List (List Bool)), 0))]
  simp

-- Even with an empty certificate the verifier rejects an incomplete pair frame.
example : ¬verify ([true], []) := by decide

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
