/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.PDA.MirrorGuessStack

/-! # The guess preserves actual letters, not just the remaining height -/

namespace CSLibExtTest.MirrorGuessStack

open MirrorGuess

-- Push 01, then consume one matching 1. Only 0 is left over the bottom marker.
example : machine.Derives (machine.initConfig [false,true,true,false])
    ⟨true,[false],[some false,none]⟩ :=
  (compare_reachable _ [false] _).mpr ⟨[false,true],[true],rfl,rfl⟩

-- A guess after two letters is the correct length for 0101, but the bits do not match.
example : [false,true,false,true] ∉ machine.accepts := by
  intro h
  obtain ⟨p,he,_⟩ := (accepts_iff _).mp h
  have hr := congrArg List.reverse he
  rw [List.reverse_append,List.reverse_reverse,← he] at hr
  contradiction

-- A palindrome of odd length cannot be obtained by the silent switch (no symbol consumed).
example : [true,false,true] ∉ machine.accepts := by
  intro h
  obtain ⟨p,he,_⟩ := (accepts_iff _).mp h
  have hl := congrArg List.length he
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil] at hl
  omega

example : [] ∈ machine.accepts := (accepts_iff _).mpr ⟨[],rfl,fun _ he => by simpa using he.symm⟩

end CSLibExtTest.MirrorGuessStack
