/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipHardness

namespace MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed subsetSumDec singleLetterCFLMembershipDec :=
  subsetSumDec_polyManyOneRed_singleLetterCFLMembership

-- The empty choice list and target zero still ask for one letter.
example : transform (encodeSS [] 0) = bitEncode
    (((4, 0, [(0, [(true, 0)]), (2, [])]), 1) : SingleLetterCFLMembershipInstance) :=
  transform_encode [] 0

-- The two occurrences can both contribute, despite sharing a nonterminal.
example : singleLetterCFLMembershipDec (transform (encodeSS [0, 3, 3] 6)) = true := by
  rw [← correct, subsetSumDec_encodeSS_eq_true]
  exact ⟨[3, 3], (List.Sublist.refl _).cons 0, rfl⟩

-- One occurrence cannot contribute twice.
example : singleLetterCFLMembershipDec (transform (encodeSS [3] 6)) = false := by
  rw [← correct, Bool.eq_false_iff, ne_eq, subsetSumDec_encodeSS_eq_true]
  rintro ⟨l, hl, he⟩
  rcases List.sublist_cons_iff.mp hl with h | ⟨r, rfl, h⟩ <;>
    simp [List.sublist_nil.mp h] at he

-- A zero exponent is malformed, even for a grammar with an empty production.
example : singleLetterCFLMembershipDec (bitEncode
    (((1, 0, [(0, [])]), 0) : SingleLetterCFLMembershipInstance)) = false := by
  simp [singleLetterCFLMembershipDec, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership
