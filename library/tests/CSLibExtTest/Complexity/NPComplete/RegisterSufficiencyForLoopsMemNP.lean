/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsMemNP

/-!
# Tests of the register sufficiency verifier

Exercise wrap-around, the arithmetic witnesses, occurrence tags and malformed bit strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyForLoopsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops

example : registerSufficiencyForLoopsDec ∈ Cslib.Complexity.NP :=
  registerSufficiencyForLoops_mem_NP

private theorem verify_encoded (i : RegisterSufficiencyForLoopsInstance) (C : Certificate) :
    verify (bitEncode i, bitEncode C) = true ↔ Accepted i C := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact checkRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- The starts are 15 and 1, so the first lifetime uses 3 and 0, and the second uses 1 and 2.
private def wrap : RegisterSufficiencyForLoopsInstance := (4, [(15, 2), (1, 2)], 1)
private def assignment : Certificate :=
  [((1, 0, 3, 5, 7), [0, 4, 8, 12]), ((2, 0, 1, 3, 5), [0])]

example : verify (bitEncode wrap, bitEncode assignment) = true := by
  rw [verify_encoded]
  simp [Accepted, wrap, assignment, Valid, Supported, Tagged, Compatible, Fits]

-- With the second variable starting at zero, the same register overlaps across the seam.
example : pairRaw (bitEncode (((1, 0, 3, 5, 7), [0, 4, 8, 12]) : Entry))
    (bitEncode (((2, 0, 0, 1, 4), [0]) : Entry)) = false := by
  rw [← Bool.not_eq_true, pairRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Compatible, Fits]

-- The multiple 8 needs a parent: with period 4, both routes to 8 require 4 in the list.
example : ¬ Supported 4 [0, 8] := by simp [Supported]

-- A noncanonical one-bit encoding of two registers still decodes. With no variables the
-- certificate is empty, but the period and register count must both remain positive.
example : verify (delimit (bitEncode (4 : ℕ)) ++ delimit [] ++ [false], []) = true := by
  decide

example : verify (bitEncode ((0, [], 2) : RegisterSufficiencyForLoopsInstance), []) = false := by
  decide

-- Reusing the same tag must not allow a conflict to pass as a self-comparison.
example : verify (bitEncode ((4, [(1, 2), (1, 2)], 1) : RegisterSufficiencyForLoopsInstance),
    bitEncode ([((1, 0, 1, 3, 5), [0]), ((1, 0, 1, 3, 5), [0])] : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_encoded]
  simp [Accepted, Tagged]

-- Longer than a whole period is allowed for an unshared variable.
example : verify (bitEncode ((2, [(0, 7)], 1) : RegisterSufficiencyForLoopsInstance),
    bitEncode ([((1, 0, 0, 7, 2), [0])] : Certificate)) = true := by
  rw [verify_encoded]
  simp [Accepted, Valid, Supported, Compatible]

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := RegisterSufficiencyForLoopsInstance) [true] = none := rfl
  simp [verify, h]

example (x : List Bool) : verify (x, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyForLoopsMemNP
