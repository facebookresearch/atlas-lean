/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-! # Identifying a binary parse algebra from shallow complete traces -/

@[expose] public section
namespace TernaryOp

/-- **The triple readings expose both choices of root association on three input leaves.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary fork shapes. The two fixed-shape observations are local. Defined here. -/
def Same {A : Type*} (f g : A → A → A) := ∀ x y z,f (f x y) z=g (g x y) z ∧ f x (f y z)=g x (g y z)

/-- **Three-leaf aliases have one intermediate permutation, resolved by four-leaf readings.**
Assume both tables produce every state and distinguish unequal first operands by
some right operand. Agreement on both ternary shapes is then equivalent to a unique
intermediate permutation that maps each $f$-output to the corresponding $g$-output, possibly
fixing it, and cancels in either input slot at its parent. Under that agreement all left-comb
four-leaf readings agree precisely when the two binary tables themselves agree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered binary parse trees. The shallow table inverse is local. Proved here. -/
theorem identify {A : Type*} (f g : A → A → A) (onto : ∀ a, ∃ x y, f x y = a)
    (onto' : ∀ a, ∃ x y, g x y = a) (rows : Function.Injective f) (rows' : Function.Injective g) :
    let fits := fun p : A ≃ A => (∀ x y,g x y=p (f x y)) ∧
      (∀ x y,g (p x) y=f x y) ∧ ∀ x y,g x (p y)=f x y
    (Same f g ↔ ∃! p,fits p) ∧
      (Same f g → ((∀ a b c d,f (f (f a b) c) d=g (g (g a b) c) d) ↔ f=g)) := by
  classical
  intro fits
  constructor
  · constructor
    · intro same
      have kernel a b c d : f a b=f c d ↔ g a b=g c d := by
        constructor
        · intro h; apply rows'; funext z; rw [←(same a b z).1,←(same c d z).1,h]
        · intro h; apply rows; funext z; rw [(same a b z).1,(same c d z).1,h]
      choose l r rep using onto
      let p := fun x => g (l x) (r x)
      have value x y : g x y=p (f x y) := (kernel ..).1 (rep _).symm
      have inj : Function.Injective p := by
        intro x y h; have e := (kernel (l x) (r x) (l y) (r y)).2 h; simpa [rep] using e
      have surj : Function.Surjective p := by
        intro a; obtain ⟨x,y,e⟩ := onto' a; exact ⟨f x y,(value x y).symm.trans e⟩
      let P := Equiv.ofBijective p ⟨inj,surj⟩
      refine ⟨P,⟨value,?_,?_⟩,?_⟩
      · intro x y; change g (g (l x) (r x)) y=_; rw [←(same ..).1,rep]
      · intro x y; change g x (g (l y) (r y))=_; rw [←(same ..).2,rep]
      · intro q fit; apply Equiv.ext; intro x; rw [←rep x]; exact (fit.1 _ _).symm.trans (value _ _)
    · rintro ⟨p,⟨out,l,r⟩,_⟩ x y z; exact ⟨by rw [out x y,l],by rw [out y z,r]⟩
  · intro same; constructor
    · intro four; funext x y; obtain ⟨a,b,e⟩ := onto x; obtain ⟨c,d,h⟩ := onto a
      have z := four c d b y; rw [←(same c d b).1,h,e] at z; exact z
    · rintro rfl; exact fun _ _ _ _ => rfl

end TernaryOp
