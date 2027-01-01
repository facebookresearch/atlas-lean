/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.DA.MinimallyAdequateTeacher

/-! # Teacher queries for one-state automata on a binary alphabet -/

open Cslib.Automata

namespace MinimallyAdequateTeacherTest

private def acceptAll : DFA Bool Unit := ⟨fun _ _ => (), (), Set.univ⟩
private def rejectAll : DFA Bool Unit := ⟨fun _ _ => (), (), ∅⟩

private def proposal (M : DFA Bool Unit) : {L : Language Bool // L.IsRegular} :=
  ⟨M.accepts, ⟨Unit, inferInstance, M, rfl⟩⟩

-- Both kinds of affirmative answer, including membership of the empty word.
example (T : MinimallyAdequateTeacher (proposal acceptAll)) :
    T.membership [] = true ∧ T.queryDFA acceptAll = none := by
  refine ⟨(T.membership_spec []).mpr (Set.mem_univ _), ?_⟩
  rw [MinimallyAdequateTeacher.queryDFA, T.equivalence_eq_none_iff]
  rfl

example (T : MinimallyAdequateTeacher (proposal rejectAll)) :
    T.membership [true] = false := by
  simpa [proposal, DFA.mem_accepts, rejectAll] using
    (T.membership_spec [true]).not

-- The empty word would separate the languages, but a longer word is also allowed.
example : ∃ T : MinimallyAdequateTeacher (proposal acceptAll),
    T.queryDFA rejectAll = some [true, false] := by
  apply (MinimallyAdequateTeacher.exists_equivalence_eq_iff
    (proposal acceptAll) (proposal rejectAll) (some [true, false])).mpr
  exact Or.inl ⟨Set.mem_univ _, Set.notMem_empty _⟩

-- A counterexample may instead belong only to the proposed language.
example : ∃ T : MinimallyAdequateTeacher (proposal rejectAll),
    T.queryDFA acceptAll = some [] := by
  apply (MinimallyAdequateTeacher.exists_equivalence_eq_iff
    (proposal rejectAll) (proposal acceptAll) (some [])).mpr
  exact Or.inr ⟨Set.mem_univ _, Set.notMem_empty _⟩

end MinimallyAdequateTeacherTest
