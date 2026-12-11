/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A parity DNF needs one term per accepting pattern on its relevant bits.**
Use $k+1$ parity bits and any number of unused bits. Each conjunction prescribes values on
an arbitrary subset of each block. A union computing positive parity must have every term
fix the entire parity block. The least possible term count is $2^k$, attained by leaving
all unused bits free and specifying one term per positive-parity pattern.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.12(a,b), p. 108, asks for the parity DNF construction and its
tight size on all n bits. The minimum for parity on any nonempty frequency set inside a possibly
larger cube, and the requirement that every consistent term fix that entire set, are proved
here. -/
theorem parity_dnf_term_minimum (k m : ℕ) :
    let T := (Finset (Fin (k+1)) × BoolCube (k+1)) × (Finset (Fin m) × BoolCube m)
    let sat := fun (t : T) (x : BoolCube (k+1)) (y : BoolCube m) =>
      (∀ i∈t.1.1,x i=t.1.2 i) ∧ ∀ j∈t.2.1,y j=t.2.2 j
    let good := fun D : Finset T => ∀ x y,(∃ t∈D,sat t x y) ↔ cubeChi (k+1) univ x=1
    (∀ D,good D → ∀ t∈D,t.1.1=univ) ∧ IsLeast {s : ℕ | ∃ D,good D ∧ D.card=s} (2^k) := by
  classical
  intro T sat good
  let A := univ.filter (fun x : BoolCube (k+1) => cubeChi (k+1) univ x=1)
  have inA x : x∈A ↔ cubeChi (k+1) univ x=1 := by simp [A]
  have card : A.card=2^k := by
    let flip := fun x : BoolCube (k+1) => flipCoord x 0
    have swaps x : flip x∈A ↔ x∉A := by
      simp only [inA,flip,cubeChi_flipCoord,mem_univ,ite_true]
      rcases cubeChi_eq_one_or_neg_one univ x with h|h <;> norm_num [h]
    have e : Aᶜ.image flip=A := by
      ext x; constructor
      · rintro h; obtain ⟨y,hy,rfl⟩ := mem_image.mp h; exact (swaps y).mpr (mem_compl.mp hy)
      · intro h
        exact mem_image.mpr ⟨flip x,mem_compl.mpr (fun e => (swaps x).mp e h),
          flipCoord_flipCoord ..⟩
    have equal : A.card=Aᶜ.card := (congrArg Finset.card e).symm.trans
      (card_image_of_injective _ (flipCoord_involutive 0).injective)
    have tot := card_add_card_compl A; rw [card_boolCube,pow_succ] at tot; omega
  have full D (d : good D) (t : T) (ht : t∈D) : t.1.1=univ := by
    apply eq_univ_of_forall; intro i; by_contra miss
    have base := (d t.1.2 t.2.2).mp ⟨t,ht,fun _ _ => rfl,fun _ _ => rfl⟩
    have e := (d (flipCoord t.1.2 i) t.2.2).mp ⟨t,ht,fun j hj => flipCoord_apply_of_ne _
      (fun eq => miss (eq ▸ hj)),fun _ _ => rfl⟩
    rw [cubeChi_flipCoord,ite_eq_left (mem_univ i),base] at e; norm_num at e
  let term := fun x : BoolCube (k+1) => (((univ,x),(∅,fun _ => true)) : T)
  have gt : good (A.image term) := by
    intro x y; constructor
    · rintro ⟨t,ht,hit⟩; obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      have e : x=z := funext fun i => hit.1 i (mem_univ _); exact e ▸ (inA z).mp hz
    · intro hx; refine ⟨term x,mem_image.mpr ⟨x,(inA x).mpr hx,rfl⟩,fun _ _ => rfl,?_⟩; simp [term]
  refine ⟨full,⟨⟨A.image term,gt,?_⟩,?_⟩⟩
  · rw [card_image_of_injective _ (fun x y eq => congrArg (fun t : T => t.1.2) eq),card]
  · rintro s ⟨D,d,rfl⟩; rw [←card]
    apply le_trans _ (card_image_le (s := D) (f := fun t : T => t.1.2))
    apply card_le_card; intro x hx; obtain ⟨t,ht,hit⟩ := (d x (fun _ => true)).mpr ((inA x).mp hx)
    exact mem_image.mpr ⟨t,ht,funext fun i =>
      (hit.1 i (by rw [full D d t ht]; exact mem_univ _)).symm⟩

end BooleanCube
