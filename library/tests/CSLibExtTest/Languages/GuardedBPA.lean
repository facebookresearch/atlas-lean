/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.GuardedBPA

/-! # Guarded BPA examples -/

namespace Cslib.GuardedBPA

-- The variable true offers both actions. The variable false offers only false.
private def choices : GuardedBPA Bool Bool where
  labels X := if X then {false, true} else {false}
  nonempty X := by cases X <;> exact ⟨false, by decide⟩
  continuation _ _ := []

example : choices.lts.Tr [true, false] false [false] := ⟨by decide, rfl⟩
example : choices.lts.Tr [true, false] true [false] := ⟨by decide, rfl⟩

example : choices.lts.HomSimilarity [false] [true] := by
  refine ⟨fun p q => p = [false] ∧ q = [true] ∨ p = [] ∧ q = [], Or.inl ⟨rfl, rfl⟩, ?_⟩
  apply (choices.isHomSimulation_iff _).mpr
  rintro X p q (⟨h, rfl⟩ | ⟨h, _⟩) a
  · cases h
    have ha : a.val = false := Finset.mem_singleton.mp a.property
    exact ⟨[], ⟨by rw [ha]; decide, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · cases h

example : ¬choices.lts.HomSimilarity [true] [false] := by
  rintro ⟨R, h, sim⟩
  have step : choices.lts.Tr [true] true [] := ⟨by decide, rfl⟩
  obtain ⟨_, ⟨ha, _⟩, _⟩ := sim h true [] step
  exact (by decide : true ∉ choices.labels false) ha

example : choices.lts.HomSimilarity [] [false] := choices.nil_homSimilarity _

example : ¬choices.lts.HomSimilarity [false] [] :=
  (choices.homSimilarity_nil_iff _).not.mpr (by decide)

-- Replacing the head by two variables preserves the whole suffix.
private def grow : GuardedBPA Bool Unit where
  labels _ := {()}
  nonempty _ := ⟨(), by decide⟩
  continuation X _ := [X, !X]

example : Cslib.Language.IsGreibachNormalForm (grow.toGrammar true) :=
  grow.isGreibachNormalForm_toGrammar true

example : (grow.toGrammar true).Produces
    ([true, false].map Symbol.nonterminal)
    (Symbol.terminal () :: [true, false, false].map Symbol.nonterminal) :=
  (grow.tr_iff_produces true [true, false] () [true, false, false]).mp ⟨by decide, rfl⟩

example : ¬∃ a q, grow.lts.Tr [] a q := (grow.exists_tr_iff []).not.mpr (by simp)

end Cslib.GuardedBPA
