/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Certificates for monotonicity on a finite ordered table -/

@[expose] public section
namespace MonoEvidence
open Finset

/-- **The boundary consists of maximal zero entries and minimal one entries.**
A boundary entry can be changed on its own without destroying a monotone labeling.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies input-coordinate
observations. The boundary model is local. Defined here. -/
def Boundary {I : Type*} [PartialOrder I] (x : I → Bool) (i : I) :=
  (x i=false → ∀ j,i < j → x j=true) ∧ (x i=true → ∀ j,j < i → x j=false)

/-- **A query set certifies the monotonicity verdict against arbitrary Boolean completions.**
In particular a competing completion is not promised to be monotone.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines input certificates.
The tested property is local. Defined here. -/
def Cert {I : Type*} [PartialOrder I] (x : I → Bool) (C : Finset I) :=
  ∀ y : I → Bool,(∀ j ∈ C,y j=x j) → (Monotone y ↔ Monotone x)

open scoped Classical in
/-- **Omittable points on a positive input are exactly boundary antichains.**
Thus the minimum number of probes plus the maximum size of such an antichain is the
number of positions. On a negative input the read entries must contain an inverted
comparable pair; one such pair suffices, so the smallest negative certificate has
two probes. The distinction is between certifying a verdict and teaching the labels
under a promise on the unknown table.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives certificate complexity.
The ordered-table classification is local. Proved here. -/
theorem classify {I : Type*} [Fintype I] [PartialOrder I] [DecidableEq I] (x : I → Bool) :
    let good := fun U : Finset I => (∀ i ∈ U,Boundary x i) ∧ ∀ i ∈ U,∀ j ∈ U,¬i < j
    let cost := {k | ∃ C : Finset I,Cert x C ∧ C.card=k}
    (Monotone x → (∀ C,Cert x C ↔ good Cᶜ) ∧
      IsLeast cost (Fintype.card I-(univ.powerset.filter good).sup Finset.card)) ∧
    (¬Monotone x → (∀ C,Cert x C ↔ ∃ i ∈ C,∃ j ∈ C,i < j ∧ x i=true ∧ x j=false) ∧
      IsLeast cost 2) := by
  classical
  intro good cost
  have mono (y : I → Bool) : Monotone y ↔ ∀ i j,i < j → y i=true → y j=true := by
    constructor
    · intro h i j lt t; have z := h lt.le; exact Bool.le_iff_imp.mp z t
    · intro h i j le; rcases lt_or_eq_of_le le with lt|rfl
      · cases t : y i
        · exact Bool.false_le _
        · rw [h i j lt t]
      · exact le_rfl
  constructor
  · intro mx; have test (C : Finset I) : Cert x C ↔ good Cᶜ := by
      constructor
      · intro cert
        have forbid {i j : I} (lt : i < j) (iok : i ∉ C ∨ x i=true)
            (jok : j ∉ C ∨ x j=false) : False := by
          let y (k) := if k=i then true else if k=j then false else x k
          have fixed (k) (m : k ∈ C) : y k=x k := by dsimp [y]; split_ifs <;> grind
          have ym := (mono y).1 ((cert y fixed).2 mx) i j lt (by simp [y])
          simp [y,lt.ne.symm] at ym
        constructor
        · intro i im; have no := mem_compl.mp im; constructor
          · intro _ j lt; cases e : x j
            · exact (forbid lt (Or.inl no) (Or.inr e)).elim
            · rfl
          · intro _ j lt; cases e : x j
            · rfl
            · exact (forbid lt (Or.inr e) (Or.inl no)).elim
        · intro i im j jm lt; exact forbid lt (Or.inl (mem_compl.mp im)) (Or.inl (mem_compl.mp jm))
      · rintro ⟨bd,ac⟩ y eq; refine ⟨fun _ => mx,fun _ => (mono y).2 ?_⟩; intro i j lt yi
        by_cases im : i ∈ C <;> by_cases jm : j ∈ C
        · rw [eq _ jm]; apply (mono x).1 mx i j lt; simpa [eq i im] using yi
        · have xi : x i=true := (eq _ im) ▸ yi
          have xj := (mono x).1 mx i j lt xi; have bad := (bd j (mem_compl.mpr jm)).2 xj i lt
          rw [xi] at bad; contradiction
        · rw [eq _ jm]; cases e : x i
          · exact (bd i (mem_compl.mpr im)).1 e j lt
          · exact (mono x).1 mx i j lt e
        · exact (ac i (mem_compl.mpr im) j (mem_compl.mpr jm) lt).elim
    let M := (univ : Finset I).powerset.filter good
    have zero : ∅ ∈ M := by simp [M,good]
    obtain ⟨U,um,eq⟩ := exists_mem_eq_sup M ⟨∅,zero⟩ Finset.card
    refine ⟨test,⟨Uᶜ,(test _).2 (by simpa using (mem_filter.mp um).2),by rw [card_compl,eq]⟩,?_⟩
    rintro _ ⟨C,ok,rfl⟩
    have cm : Cᶜ ∈ M := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(test _).1 ok⟩
    have b := le_sup (f:=Finset.card) cm; have s := card_compl_add_card C
    change Fintype.card I-M.sup Finset.card ≤ C.card; omega
  · intro no; have test (C : Finset I) : Cert x C ↔
        ∃ i ∈ C,∃ j ∈ C,i < j ∧ x i=true ∧ x j=false := by
      constructor
      · intro c; by_contra! none
        let y (j : I) := decide (∃ i ∈ C,x i=true ∧ i ≤ j)
        have ym : Monotone y := (mono y).2 (by
          intro i j lt yes; obtain ⟨k,km,v,le⟩ := of_decide_eq_true yes
          exact decide_eq_true ⟨k,km,v,le.trans lt.le⟩)
        apply no ((c y ?_).1 ym); intro j jm; cases v : x j
        · apply decide_eq_false; rintro ⟨i,im,xi,le⟩
          rcases lt_or_eq_of_le le with lt|rfl
          · exact (none i im j jm lt xi) v
          · simp_all
        · exact decide_eq_true ⟨j,jm,v,le_rfl⟩
      · rintro ⟨i,im,j,jm,lt,xi,xj⟩ y eq; refine ⟨?_,fun h => (no h).elim⟩; intro ym
        have h := (mono y).1 ym i j lt ((eq _ im).trans xi); rw [eq _ jm,xj] at h; contradiction
    have whole : Cert x univ := by
      intro y h; have eq : y=x := funext (fun i => h i (mem_univ _)); rw [eq]
    obtain ⟨i,_,j,_,lt,a,b⟩ := (test _).1 whole
    refine ⟨test,⟨{i,j},(test _).2 ⟨i,by simp,j,by simp,lt,a,b⟩,by simp [lt.ne]⟩,?_⟩
    rintro _ ⟨C,c,rfl⟩; obtain ⟨u,um,v,vm,lt,_,_⟩ := (test _).1 c
    have h : {u,v} ⊆ C := insert_subset um (singleton_subset_iff.mpr vm)
    simpa [lt.ne] using card_le_card h

end MonoEvidence
