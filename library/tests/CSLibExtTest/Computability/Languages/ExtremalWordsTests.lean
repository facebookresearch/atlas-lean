/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ExtremalWords

/-! # Directions and strictness for extremal factors -/

open Cslib.Language

example {α : Type*} {L : Language α} (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧ ∀ u v, u ++ w ++ v ∈ L → u = [] ∧ v = []} :=
  IsRegular.factor_maximal_words h

private def twoWords : Language Bool := {[], [true]}

-- The empty word in L rules out all nonempty factor-minimal members, not the empty word itself.
example : [] ∈ twoWords ∧ ∀ u x v : List Bool, u ++ x ++ v = [] → x ∈ twoWords →
    u = [] ∧ v = [] := by
  refine ⟨Or.inl rfl, ?_⟩
  intro u x v he _
  simpa using (show u = [] ∧ x = [] ∧ v = [] by simpa [and_assoc] using he).imp_right And.right

example : ¬ (∀ u x v : List Bool, u ++ x ++ v = [true] → x ∈ twoWords → u = [] ∧ v = []) := by
  intro h
  have a := (h [true] [] [] rfl (Or.inl rfl)).1
  cases a

-- Removing a proper prefix makes a suffix, not an arbitrary subsequence.
example : ¬ (∀ u v : List Bool, u ++ v = [false, true] → v ∈ ({[true]} : Language Bool) → u = []) := by
  intro h
  exact List.cons_ne_nil _ _ (h [false] [true] rfl rfl)
