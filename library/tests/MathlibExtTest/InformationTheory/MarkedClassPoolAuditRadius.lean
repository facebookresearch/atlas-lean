/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MarkedClassPoolAuditRadius
import Mathlib.Tactic

open InformationTheory

-- An all-three probe cannot certify that 0 and 2 have different classes. A localized
-- edit joins those two while leaving the probe's negative verdict unchanged.
example : ∃ Q : Fin 3 → Fin 3 → Prop,Equivalence Q ∧ Q 0 2 ∧ ¬(∀ i j,Q i j) := by
  let P := fun i j : Fin 3 => i.val/2=j.val/2
  have p : Equivalence P := ⟨fun _ => rfl,fun e => e.symm,fun e f => e.trans f⟩
  let M := fun _ : Unit => (Set.univ : Set (Fin 3))
  let allow := fun U : Set Unit => ()∉U
  have h := (marked_class_pool_audit_radius P p 0 2 M allow (fun U V inc ok hu => ok (inc hu))).2
  let t : Set (Fin 3) := {i | i=0 ∨ i=2}
  obtain ⟨Q,hq,flip,pass⟩ := h.mpr ⟨t,⟨by simp [t],by norm_num [t,P,Fin.val_ofNat],by
    intro i hi; rcases hi with rfl|rfl; exact Or.inl rfl; exact Or.inr rfl⟩,by
    intro bad; apply bad; constructor
    · intro sol; have e := sol 0 (by simp [M]) 2 (by simp [M]); norm_num [P,Fin.val_ofNat] at e
    · intro sol; have e := sol 0 (by simp [M]) 1 (by simp [M]); norm_num [t] at e⟩
  refine ⟨Q,hq,flip.mpr (by decide),?_⟩; intro all'
  have agree : (∀ i∈M (),∀ j∈M (),P i j) ↔ ∀ i∈M (),∀ j∈M (),Q i j := by
    by_contra ne; exact pass ne
  have e := (agree.mpr fun i _ j _ => all' i j) 0 (by simp [M]) 2 (by simp [M])
  exact (by decide : ¬P 0 2) e
