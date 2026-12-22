/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MultiwayCutMemNP

/-!
# Tests for the MULTIWAY CUT verifier

A path with many isolated vertices needs one cut. Check the budget, propagation along the
remaining edge, the empty terminal list, and a repeated terminal with different bit codes.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiwayCutMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.MultiwayCut

example : multiwayCutDec ∈ Cslib.Complexity.NP := multiwayCut_mem_NP

private def path (k : ℕ) : MultiwayCutInstance := (2 ^ 80, [(0, 1), (1, 2)], [2, 0], k)

private def splitPath : Certificate := ([(1, 2)], [(0, 0), (1, 0), (2, 2)])

example : verify (bitEncode (path 1), bitEncode splitPath) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed, Separates, path, splitPath]

example : verify (bitEncode (path 0), bitEncode splitPath) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Separates, path, splitPath]

-- Vertex 1 cannot be omitted from the side of terminal 0 while (0, 1) is kept.
example : verify (bitEncode (path 1),
    bitEncode (([(1, 2)], [(0, 0), (2, 2)]) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Separates, path]

example : verify (bitEncode ((3, [(0, 1)], [], 0) : MultiwayCutInstance),
    bitEncode (([], []) : Certificate)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed, Separates]

-- The two representations of 2 are different frames but not different terminals.
example : distinct (fun a b => decide (Computability.decodeNat a = Computability.decodeNat b))
    (delimit [false] ++ delimit [false, true]) = false := by
  decide +kernel

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := MultiwayCutInstance) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.MultiwayCutMemNP
