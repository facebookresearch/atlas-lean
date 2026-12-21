/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenyMemNP

/-!
# Tests for the Steiner phylogeny verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny

open MetaMathlibExt.BitstringEncoding

private def opposite (k : ℕ) : SteinerProblemInPhylogenyInstance :=
  (2, [[false, false], [true, true]], k)

-- The intermediate vertex is not a species. The records need not be in depth order.
private def bridge : Certificate := ([false, false], [(2, [true, true]), (1, [true, false])])

example : verify (bitEncode (opposite 2), bitEncode bridge) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  rw [checkRaw_eq (bitDecode_bitEncode (opposite 2)) (bitDecode_bitEncode bridge)]
  decide

example : steinerProblemInPhylogenyDec (bitEncode (opposite 2)) = true := by
  simp only [steinerProblemInPhylogenyDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact sound (r := bridge.1) (l := bridge.2) (by decide)

-- Too few edges, a two-bit jump, or a parent that is not at a smaller depth.
example : check (opposite 1) bridge = false := by decide
example : check (opposite 2) ([false, false], [(1, [true, true])]) = false := by decide
example : check (opposite 2) ([false, false], [(1, [true, true]), (1, [true, false])]) = false := by
  decide

-- Missing species and malformed lengths, including a truncated witness label.
example : check (opposite 2) ([false, false], [(1, [true, false])]) = false := by decide
example : check (opposite 2) ([false, false], [(1, [true])]) = false := by decide
example : check (2, [[false]], 1) ([false, false], []) = false := by decide

-- Zero-dimensional and repeated species need no edges, but an empty input list is invalid.
example : check (0, [[], []], 0) ([], []) = true := by decide
example : check (0, [], 0) ([], []) = false := by decide
example : check (opposite (2 ^ 80)) bridge = true := by decide

example (w : List Bool) : verify ([true], w) = false := by
  have hx : bitDecode (α := SteinerProblemInPhylogenyInstance) [true] = none := rfl
  simp [verify, hx]

example (x : List Bool) : verify (x, [true]) = false := by
  have hw : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, hw]

example : steinerProblemInPhylogenyDec ∈ Cslib.Complexity.NP :=
  steinerProblemInPhylogeny_mem_NP

end MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny
