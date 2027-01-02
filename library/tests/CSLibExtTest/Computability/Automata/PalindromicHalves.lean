/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.PalindromicHalves
import CSLibExt.Computability.Automata.SuffixNfaShortestCutBound

/-! # Tests for palindromic halves and short accepted palindromes -/

open NfaCuts

-- The suffix 10 can be completed with a central 1, or with no central letter.
example : [false] ∈ ten.palindromicHalves.accepts := by
  exact ten.mem_accepts_palindromicHalves.mpr ⟨[true], le_rfl, (optimal.1 _).mpr ⟨[false], rfl⟩⟩

example : [false, true] ∈ ten.palindromicHalves.accepts := by
  exact ten.mem_accepts_palindromicHalves.mpr
    ⟨[], Nat.zero_le _, (optimal.1 _).mpr ⟨[false, true], rfl⟩⟩

-- Doubling 10 gives an accepted word, but reflecting it does not.
example : [true, false] ∉ ten.palindromicHalves.accepts := by
  rw [ten.mem_accepts_palindromicHalves]
  rintro ⟨c, -, h⟩
  obtain ⟨u, hu⟩ := (optimal.1 _).mp h
  have := congrArg List.reverse hu
  simp at this

example : ten.palindromicHalves.accepts.IsRegular := ten.palindromicHalves_spec.2.2

example : ∃ w ∈ ten.accepts, w.Palindrome ∧ w.length < 18 := by
  have h : [false, true, false] ∈ ten.accepts := (optimal.1 _).mpr ⟨[false], rfl⟩
  simpa using ten.exists_short_accepted_palindrome ⟨_, h, .of_reverse_eq rfl⟩

-- A one-state machine on the empty alphabet accepts just the empty word.
private def onlyEmpty : NFA Empty Unit where
  step _ a := a.elim
  start := Set.univ
  accept := Set.univ

example : [] ∈ onlyEmpty.palindromicHalves.accepts := by
  exact onlyEmpty.mem_accepts_palindromicHalves.mpr ⟨[], Nat.zero_le _, (), trivial, trivial⟩

example : ∃ w ∈ onlyEmpty.accepts, w.Palindrome ∧ w.length < 2 := by
  simpa using onlyEmpty.exists_short_accepted_palindrome ⟨[], ⟨(), trivial, trivial⟩, .nil⟩
