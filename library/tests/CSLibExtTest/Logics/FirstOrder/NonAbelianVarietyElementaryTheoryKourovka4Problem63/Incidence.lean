/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Incidence

open Cslib.GroupInterpretation

variable {B : Type} [Group B] (c : Coeff B)

example (d : Colored Bool Empty) (x : d.Model c) : ¬ Atom (d.guards c) true x := by
  rw [Colored.atom_iff]
  rintro ⟨v, -⟩
  exact v.elim

example (d : Colored Bool ℕ) {u v : ℕ} (h : d.edge u v) :
    ∃ x y : d.Model c, Atom (d.guards c) (d.color v) x ∧
      Atom (d.guards c) (d.color u) y ∧ Overlap x y := by
  obtain ⟨x, hx⟩ := d.exists_rep c v
  obtain ⟨y, hy⟩ := d.exists_rep c u
  exact ⟨x, y, Colored.atom_iff.mpr ⟨v, rfl, hx⟩, Colored.atom_iff.mpr ⟨u, rfl, hy⟩,
    (hx.overlap hy).mpr (.inr (.inr h))⟩

open Tables

example (T : ∀ _ : Unit, (Empty → ℕ) → Prop) (x : Empty → (graph T).Model c) :
    Reads ((graph T).guards c) () x ↔ T () Empty.elim :=
  reads_iff (fun i ↦ i.elim)
