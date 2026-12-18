/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidatesDefs

namespace MetaMathlibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PluralityConstructiveControlDeletingCandidates (IsUniquePluralityWinner)
open PluralityConstructiveControlAddingCandidates
  (PluralityConstructiveControlAddingCandidatesInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PluralityConstructiveControlAddingCandidatesInstance) :
    pluralityDestructiveControlAddingCandidatesDec (bitEncode i) = true ↔
      PluralityConstructiveControlAddingCandidates.WellFormed i ∧
        PluralityDestructiveControlAddingCandidatesFeasible i := by
  simp [pluralityDestructiveControlAddingCandidatesDec, bitDecode_bitEncode]

/-- Registered candidates `0, 1`, spoiler `2`, `p = 0`; two votes `2 0 1`, one vote `0 1 2` and
one vote `1 0 2`; at most `k` additions. -/
private abbrev three (k : ℕ) : PluralityConstructiveControlAddingCandidatesInstance :=
  (3, [0, 1], 0, [[2, 0, 1], [2, 0, 1], [0, 1, 2], [1, 0, 2]], k)

/-- Adding `2` takes two of `p`'s votes, and `2` beats `p`. -/
private theorem add_two : PluralityDestructiveControlAddingCandidatesFeasible (three 1) :=
  ⟨{2}, by decide, by decide, by unfold IsUniquePluralityWinner; decide⟩

/-- Among the registered candidates alone, `p` wins three to one. -/
private theorem no_add : ¬ PluralityDestructiveControlAddingCandidatesFeasible (three 0) := by
  rintro ⟨E, -, hk, hw⟩
  have : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
  subst this
  revert hw
  unfold IsUniquePluralityWinner
  decide

/-- The decision problem accepts `three 1`. -/
example : pluralityDestructiveControlAddingCandidatesDec (bitEncode (three 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold PluralityConstructiveControlAddingCandidates.WellFormed; decide,
    add_two⟩

/-- It rejects the well-formed instance `three 0`. -/
example : PluralityConstructiveControlAddingCandidates.WellFormed (three 0) ∧
    pluralityDestructiveControlAddingCandidatesDec (bitEncode (three 0)) = false := by
  refine ⟨by unfold PluralityConstructiveControlAddingCandidates.WellFormed; decide, ?_⟩
  simp [pluralityDestructiveControlAddingCandidatesDec, bitDecode_bitEncode, no_add]

/-- Malformed: `p` is not registered, which makes it lose at once. -/
example : PluralityDestructiveControlAddingCandidatesFeasible (2, [1], 0, [[0, 1]], 0) ∧
    ¬ PluralityConstructiveControlAddingCandidates.WellFormed ((2, [1], 0, [[0, 1]], 0) :
      PluralityConstructiveControlAddingCandidatesInstance) :=
  ⟨⟨∅, by decide, by decide, by unfold IsUniquePluralityWinner; decide⟩,
    by unfold PluralityConstructiveControlAddingCandidates.WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : pluralityDestructiveControlAddingCandidatesDec [true] = false := by
  have h : bitDecode (α := PluralityConstructiveControlAddingCandidatesInstance) [true] =
      none := rfl
  simp [pluralityDestructiveControlAddingCandidatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates
