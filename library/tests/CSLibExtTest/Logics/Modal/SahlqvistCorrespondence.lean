/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SahlqvistCorrespondence

/-!
# Frame tests for Sahlqvist correspondence

The sentences returned for T and 4 characterize reflexivity and transitivity, respectively.
An isolated point refutes T; a two-step path without its shortcut refutes 4.
-/

open Cslib.Modal Cslib.Logic.SahlqvistWanted

private abbrev Holds {W : Type} (r : W → W → Prop) (ψ : frameLanguage.Sentence) :=
  @FirstOrder.Language.Sentence.Realize frameLanguage W (frameStructure r) ψ

example : ∃ ψ : frameLanguage.Sentence,
    (∀ (W : Type) (r : W → W → Prop), Holds r ψ ↔ ∀ x, r x x) ∧
    ¬ Holds (fun _ _ : Unit => False) ψ := by
  obtain ⟨ψ, h⟩ := sahlqvist_correspondence (Atom := Unit) (φ := Formula.axiomT (.atom ()))
    (hφ := .impl ⟨.box (.atom ()), .atom (), .boxedAtom () 1, trivial, rfl⟩)
  refine ⟨ψ, ?_, ?_⟩
  · intro W r
    constructor
    · intro hp x
      exact (h W r).mp hp (fun y _ => r x y) x (fun _ hy => hy)
    · intro hr
      exact (h W r).mpr fun _ w hbox => hbox w (hr w)
  · intro hp
    exact (h Unit _).mp hp (fun _ _ => False) () (fun _ hr => hr.elim)

example : ∃ ψ : frameLanguage.Sentence,
    (∀ (W : Type) (r : W → W → Prop), Holds r ψ ↔ ∀ x y z, r x y → r y z → r x z) ∧
    ¬ Holds (fun x y : ℕ => y = x + 1) ψ := by
  obtain ⟨ψ, h⟩ := sahlqvist_correspondence (Atom := Unit) (φ := Formula.axiomFour (.atom ()))
    (hφ := .impl ⟨.box (.atom ()), .box (.box (.atom ())), .boxedAtom () 1, trivial, rfl⟩)
  refine ⟨ψ, ?_, ?_⟩
  · intro W r
    constructor
    · intro hp x y z hxy hyz
      exact (h W r).mp hp (fun t _ => r x t) x (fun _ ht => ht) y hxy z hyz
    · intro hr
      exact (h W r).mpr fun _ w hbox y hwy z hyz => hbox z (hr w y z hwy hyz)
  · intro hp
    have hfalse : (2 : ℕ) = 1 :=
      (h ℕ _).mp hp (fun y _ => y = 1) 0 (fun _ hy => hy) 1 rfl 2 rfl
    exact (by decide : (2 : ℕ) ≠ 1) hfalse
