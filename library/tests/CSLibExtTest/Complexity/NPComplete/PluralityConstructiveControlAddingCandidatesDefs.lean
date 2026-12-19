/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidatesDefs

namespace MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PluralityConstructiveControlDeletingCandidates (IsUniquePluralityWinner)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PluralityConstructiveControlAddingCandidatesInstance) :
    pluralityConstructiveControlAddingCandidatesDec (bitEncode i) = true ↔
      WellFormed i ∧ PluralityConstructiveControlAddingCandidatesFeasible i := by
  simp [pluralityConstructiveControlAddingCandidatesDec, bitDecode_bitEncode]

/-- Registered candidates `0, 1`, spoiler `2`, `p = 0`; three votes `0 1 2`, two votes `1 0 2`
and two votes `2 1 0`; at most `k` additions. -/
private abbrev three (k : ℕ) : PluralityConstructiveControlAddingCandidatesInstance :=
  (3, [0, 1], 0, [[0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 0, 2], [1, 0, 2], [2, 1, 0], [2, 1, 0]], k)

/-- Adding `2` splits `1`'s votes: `0` gets `3`, `1` and `2` get `2` each. -/
private theorem add_two : PluralityConstructiveControlAddingCandidatesFeasible (three 1) :=
  ⟨{2}, by decide, by decide, by unfold IsUniquePluralityWinner; decide⟩

/-- Among the registered candidates alone, `1` beats `p` four to three. -/
private theorem no_add : ¬ PluralityConstructiveControlAddingCandidatesFeasible (three 0) := by
  rintro ⟨E, -, hk, hw⟩
  have : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
  subst this
  revert hw
  unfold IsUniquePluralityWinner
  decide

/-- The decision problem accepts `three 1`. -/
example : pluralityConstructiveControlAddingCandidatesDec (bitEncode (three 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, add_two⟩

/-- It rejects the well-formed instance `three 0`. -/
example : WellFormed (three 0) ∧
    pluralityConstructiveControlAddingCandidatesDec (bitEncode (three 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [pluralityConstructiveControlAddingCandidatesDec, bitDecode_bitEncode, no_add]

/-- Malformed: a vote that lists only `0`, though `p` then wins with nothing added. -/
example : PluralityConstructiveControlAddingCandidatesFeasible (2, [0], 0, [[0]], 0) ∧
    ¬ WellFormed ((2, [0], 0, [[0]], 0) : PluralityConstructiveControlAddingCandidatesInstance) :=
  ⟨⟨∅, by decide, by decide, by unfold IsUniquePluralityWinner; decide⟩,
    by unfold WellFormed; decide⟩

/-- Malformed: `p` is not registered, or a registered candidate is out of range. -/
example : ¬ WellFormed ((2, [1], 0, [[0, 1]], 1) :
      PluralityConstructiveControlAddingCandidatesInstance) ∧
    ¬ WellFormed ((2, [0, 2], 0, [[0, 1]], 1) :
      PluralityConstructiveControlAddingCandidatesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : pluralityConstructiveControlAddingCandidatesDec [true] = false := by
  have h : bitDecode (α := PluralityConstructiveControlAddingCandidatesInstance) [true] =
      none := rfl
  simp [pluralityConstructiveControlAddingCandidatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates
