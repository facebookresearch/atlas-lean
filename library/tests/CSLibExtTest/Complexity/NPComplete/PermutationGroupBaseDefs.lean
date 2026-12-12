/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PermutationGroupBaseDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PermutationGroupBaseInstance) :
    permutationGroupBaseDec (bitEncode i) = true ↔ WellFormed i ∧ PermutationGroupBaseFeasible i := by
  simp [permutationGroupBaseDec, bitDecode_bitEncode]

/-- The identity of one letter, with bound `1`. -/
private abbrev trivialGroup : PermutationGroupBaseInstance := (1, [[0]], 1)

/-- The three transpositions of three letters, with bound `1`. -/
private abbrev swaps : PermutationGroupBaseInstance := (3, [[0, 2, 1], [2, 1, 0], [1, 0, 2]], 1)

/-- Every subgroup of the permutations of one letter is trivial. -/
private theorem trivial_feasible (K : ℕ) :
    PermutationGroupBaseFeasible ((1, [[0]], K) : PermutationGroupBaseInstance) :=
  ⟨∅, by simp, Subsingleton.elim _ _⟩

/-- A transposition fixing the given letter. -/
private def swapAvoiding (a : Fin 3) : Equiv.Perm (Fin 3) :=
  if a = 0 then Equiv.swap 1 2 else if a = 1 then Equiv.swap 0 2 else Equiv.swap 0 1

/-- The transposition avoiding `a` is a generator of `swaps`. -/
private theorem swapAvoiding_mem (a : Fin 3) : swapAvoiding a ∈ generators swaps := by
  fin_cases a
  · exact ⟨[0, 2, 1], by simp, by decide⟩
  · exact ⟨[2, 1, 0], by simp, by decide⟩
  · exact ⟨[1, 0, 2], by simp, by decide⟩

/-- Any single letter is fixed by a nontrivial element of the group, so no base has one
letter. -/
private theorem swaps_not_feasible : ¬ PermutationGroupBaseFeasible swaps := by
  rintro ⟨B, hB, hbot⟩
  obtain ⟨a, haB⟩ : ∃ a : Fin 3, ∀ b ∈ B, b = a := by
    rcases Finset.card_le_one.1 hB |> fun h => (Finset.eq_empty_or_nonempty B) with h | ⟨a, ha⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨a, fun b hb => Finset.card_le_one.1 hB b hb a ha⟩
  have hmem : swapAvoiding a ∈ group swaps ⊓ fixingSubgroup (Equiv.Perm (Fin 3))
      (B : Set (Fin 3)) := by
    refine ⟨Subgroup.subset_closure (swapAvoiding_mem a), ?_⟩
    show swapAvoiding a ∈ fixingSubgroup (Equiv.Perm (Fin 3)) (B : Set (Fin 3))
    rw [mem_fixingSubgroup_iff]
    intro b hb
    rw [haB b hb]
    fin_cases a <;> decide
  rw [hbot, Subgroup.mem_bot] at hmem
  have := congrArg (fun σ : Equiv.Perm (Fin 3) => σ (if a = 0 then 1 else 0)) hmem
  revert this
  fin_cases a <;> decide

/-- The decision problem accepts the trivial group on one letter with bound `1`. -/
example : permutationGroupBaseDec (bitEncode trivialGroup) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, trivial_feasible 1⟩

/-- It rejects the three transpositions of three letters with bound `1`, a well-formed
instance. -/
example : WellFormed swaps ∧ permutationGroupBaseDec (bitEncode swaps) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [permutationGroupBaseDec, bitDecode_bitEncode, swaps_not_feasible]⟩

/-- It rejects the bound `0`: the trivial group has the empty base, and only the requirement
`0 < K` rejects it. -/
example : PermutationGroupBaseFeasible ((1, [[0]], 0) : PermutationGroupBaseInstance) ∧
    permutationGroupBaseDec (bitEncode ((1, [[0]], 0) : PermutationGroupBaseInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [[0]], 0) : PermutationGroupBaseInstance) := by
    unfold WellFormed; decide
  exact ⟨trivial_feasible 0, by simp [permutationGroupBaseDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a generator that is not a permutation. -/
example : ¬ WellFormed ((2, [[0, 0]], 1) : PermutationGroupBaseInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : permutationGroupBaseDec [true] = false := by
  have h : bitDecode (α := PermutationGroupBaseInstance) [true] = none := rfl
  simp [permutationGroupBaseDec, h]

end MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase
