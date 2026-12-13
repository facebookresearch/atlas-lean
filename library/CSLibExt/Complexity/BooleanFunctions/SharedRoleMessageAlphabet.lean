/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # The alphabet of a shared two-role message encoder -/

@[expose] public section
namespace RoleCode
open Finset

/-- **Each input name has both a left and a right response profile in the table.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, deterministic communication protocols, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies two-party function
evaluation. The role profile is local. Defined here. -/
def profile {I : Type*} (f : I → I → Bool) (x : I) := (f x,fun y => f y x)

open scoped Classical in
private theorem code {J : Type*} [Fintype J] {m : Nat} (g : J → J → Bool) :
      (∃ e : J → Fin m,∃ d : Fin m → Fin m → Bool,∀ i j,d (e i) (e j)=g i j) ↔
        (univ.image (profile g)).card ≤ m := by
    classical
    let P := univ.image (profile g)
    constructor
    · rintro ⟨e,d,ok⟩
      let both := fun c => (fun j => d c (e j),fun j => d (e j) c)
      have inc : P ⊆ univ.image both := by
        intro t tm; obtain ⟨i,_,rfl⟩ := mem_image.mp tm
        exact mem_image.mpr ⟨e i,mem_univ _,Prod.ext (funext (ok i)) (funext (fun j => ok j i))⟩
      have le := (card_le_card inc).trans (card_image_le); simpa using le
    · intro size
      let c : ↥P ↪ Fin m := (Fintype.equivFin _).toEmbedding.trans
        (Fin.castLEEmb (by rw [Fintype.card_coe]; exact size))
      let e i := c ⟨profile g i,mem_image_of_mem _ (mem_univ _)⟩
      have eq {i j} (same : e i=e j) : profile g i=profile g j :=
        congrArg Subtype.val (c.injective same)
      let d i j := decide (∃ x y,e x=i ∧ e y=j ∧ g x y=true)
      refine ⟨e,d,?_⟩; intro i j; apply Bool.eq_iff_iff.mpr
      simp only [d,decide_eq_true_eq]; constructor
      · rintro ⟨x,y,xm,ym,h⟩; have l := congrFun (congrArg Prod.fst (eq xm)) y
        have r := congrFun (congrArg Prod.snd (eq ym)) i
        change g x y=g i y at l; change g i y=g i j at r; exact (l.trans r).symm.trans h
      · exact fun h => ⟨i,j,rfl,rfl,h⟩

open scoped Classical in
/-- **The least shared message alphabet has one symbol per distinct joint role profile.**
With finitely many names, if a shared encoder admitting an exact decoder assigns two names the
same message, they must be interchangeable in both roles, not just in one. Conversely the pair of
profile classes fixes the value in the cell shared by their row and column. For names that
themselves are pairs of coordinates, compare the first sender's first coordinate with the second
sender's second: two different encoders can send one coordinate each, whereas one shared code must
retain both. This realizes a quadratic gap in alphabet size.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, deterministic communication protocols, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies deterministic
communication. The role constraint and sharp example are local. Proved here. -/
theorem alphabet {I : Type*} [Fintype I] (f : I → I → Bool) (m n : Nat) :
    let shared := fun {J : Type} (g : J → J → Bool) s =>
      ∃ e : J → Fin s,∃ d : Fin s → Fin s → Bool,∀ i j,d (e i) (e j)=g i j
    let test := fun i j : Fin n × Fin n => decide (i.1=j.2)
    ((∃ e : I → Fin m,∃ d : Fin m → Fin m → Bool,∀ i j,d (e i) (e j)=f i j) ↔
        (univ.image (profile f)).card ≤ m) ∧
      (∃ l r : Fin n × Fin n → Fin n,∃ d : Fin n → Fin n → Bool,∀ i j,d (l i) (r j)=test i j) ∧
      (shared test m ↔ n*n ≤ m) := by
  classical
  intro shared test
  refine ⟨code f,⟨Prod.fst,Prod.snd,fun i j => decide (i=j),fun _ _ => rfl⟩,?_⟩
  change (∃ e : _ → Fin m,∃ d : Fin m → Fin m → Bool,∀ i j,d (e i) (e j)=test i j) ↔ _
  rw [code]; have inj : Function.Injective (profile test) := by
    intro x y h; apply Prod.ext
    · have l := congrFun (congrArg Prod.fst h) (x.1,x.1)
      exact (show y.1=x.1 by simpa [profile,test] using l).symm
    · have r := congrFun (congrArg Prod.snd h) (x.2,x.2); simpa [profile,test] using r
  simp [card_image_of_injective _ inj]

end RoleCode
