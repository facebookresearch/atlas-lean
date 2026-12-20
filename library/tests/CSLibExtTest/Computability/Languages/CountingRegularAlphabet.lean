/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.CountingRegularAlphabet
import CSLibExt.Computability.Languages.Finite

open Cslib.Language

-- The empty word can be the entire language even over a zero-letter alphabet.
example : ∃ V : Language (Fin 1), V.IsRegular ∧
    ∀ n, countAtLength ({[]} : Language (Fin 0)) n = countAtLength V n := by
  have h : IsCountingRegular ({[]} : Language (Fin 0)) :=
    isCountingRegular_of_isRegular (IsRegular.singleton_word _)
  have h' := h.exists_regular_succ
  rw [Fintype.card_fin] at h'
  exact h'

-- A deliberately oversized starting witness: every word over Unit is represented
-- by the word of the same length consisting of the first of five letters.
example : ∃ V : Language (Fin 2), V.IsRegular ∧
    ∀ n, countAtLength (⊤ : Language Unit) n = countAtLength V n := by
  let f : Unit → Fin 5 := fun _ => 0
  let L : Language (Fin 5) := Set.range (List.map f)
  have hL : L.IsRegular := by
    let D : DFA (Fin 5) Bool := ⟨fun b a => b && decide (a = 0), true, {true}⟩
    have he (w : List (Fin 5)) (s : Bool) :
        D.evalFrom s w = true ↔ s = true ∧ w ∈ L := by
      induction w generalizing s with
      | nil =>
        have : [] ∈ L := ⟨[], rfl⟩
        simp [D, this]
      | cons a w ih =>
        rw [DFA.evalFrom_cons, ih]
        have hs : a :: w ∈ L ↔ a = 0 ∧ w ∈ L := by
          constructor
          · rintro ⟨_ | ⟨u, v⟩, h⟩
            · cases h
            · exact ⟨(List.cons.inj h).1.symm, v, (List.cons.inj h).2⟩
          · rintro ⟨rfl, v, rfl⟩
            exact ⟨() :: v, rfl⟩
        simp [hs, D, and_assoc]
    refine ⟨Bool, inferInstance, D, ?_⟩
    ext w
    change D.evalFrom true w = true ↔ _
    simp [he]
  have h : IsCountingRegular (⊤ : Language Unit) := by
    refine ⟨5, L, hL, fun n => ?_⟩
    have he : lengthFiber L n = List.map f '' lengthFiber ⊤ n := by
      ext w
      constructor
      · rintro ⟨⟨v, rfl⟩, hv⟩
        exact ⟨v, ⟨trivial, by simpa using hv⟩, rfl⟩
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩
        exact ⟨⟨v, rfl⟩, by simpa using hv⟩
    have hi : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
    rw [countAtLength, countAtLength, he, (List.map_injective_iff.mpr hi).encard_image]
  simpa using h.exists_regular_succ
