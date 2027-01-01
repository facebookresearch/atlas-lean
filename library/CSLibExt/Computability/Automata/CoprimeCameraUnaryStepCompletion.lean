/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # A common one-step completion of square and cube transition tables -/

@[expose] public section
namespace StepLens

/-- **Both cameras observe powers of the same unknown one-step table.**
Incoming names are split into two groups $I$ and $J$. The square and cube tables report
names in $I$. This first group contains the square image and equals it exactly when
the square table $A$ is onto.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic transitions. The two-camera fit is local. Defined here. -/
def fits {I J : Type*} (A B : I ⊕ J → I) (f : I ⊕ J → I ⊕ J) :=
  ∀ x,f (f x)=Sum.inl (A x) ∧ f (f (f x))=Sum.inl (B x)

/-- **Uncovered square targets require distinct intermediates, and no other detours are forced.**
On the square image the successor is forced by factoring the cube through the
surjective square table. Test this proposed factor there by squaring it. Every
image name not itself a successor of any image name (including itself) needs an
exterior intermediate, with the specified square value. Such intermediates must be
distinct. Conversely any such assignment gives a common completion that steps
outside the image only where every completion must do so. This gives the exact
minimum set of exterior detours, not just a lower bound on their number.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic runs. The simultaneous completion criterion is local. Proved here. -/
theorem complete {I J : Type*} (A B : I ⊕ J → I) (onto : Function.Surjective A) (r : I → I)
    (factor : ∀ x, B x = r (A x)) :
    let Bad := {i : I // ¬∃ u,r u=i}
    let good := (∀ i,A (.inl i)=r (r i)) ∧ ∃ m : Bad → J,Function.Injective m ∧
      ∀ b,A (.inr (m b))=r b.val
    ((∃ f,fits A B f) ↔ good) ∧
      (∀ f,fits A B f → ∀ j,(¬∃ u,r u=A (.inr j)) → ∃ k,f (.inr j)=.inr k) ∧
      (good → ∃ f,fits A B f ∧ ∀ j,(∃ k,f (.inr j)=.inr k) ↔ ¬∃ u,r u=A (.inr j)) := by
  classical
  intro Bad good
  have core {f} (h : fits A B f) i : f (.inl i)=.inl (r i) := by
    obtain ⟨x,hx⟩ := onto i; rw [←hx,←(h x).1,(h x).2,factor]
  have force {f} (h : fits A B f) x (lost : ¬∃ u,r u=A x) : ∃ k,f x=.inr k := by
    cases e : f x with
    | inr k => exact ⟨k,rfl⟩
    | inl u => have q := (h x).1; rw [e,core h] at q; exact False.elim (lost ⟨u,Sum.inl.inj q⟩)
  have make (ok : good) : ∃ f,fits A B f ∧ ∀ j,(∃ k,f (.inr j)=.inr k) ↔ ¬∃ u,r u=A (.inr j) := by
    obtain ⟨sq,m,inj,match'⟩ := ok
    let out : J → I ⊕ J := fun j =>
      if h : ∃ b,m b=j then .inl h.choose.val
      else if h : ∃ u,r u=A (.inr j) then .inl h.choose
      else .inr (m ⟨A (.inr j),h⟩)
    let f : I ⊕ J → I ⊕ J := Sum.elim (fun i => .inl (r i)) out
    have atRep (b : Bad) : out (m b)=.inl b.val := by
      have h : ∃ d,m d=m b := ⟨b,rfl⟩; dsimp only [out]; rw [dite_eq_left h,inj h.choose_spec]
    have marked {j} (h : ∃ b,m b=j) : r h.choose.val=A (.inr j) :=
      (match' h.choose).symm.trans (congrArg (fun k => A (.inr k)) h.choose_spec)
    have square x : f (f x)=Sum.inl (A x) := by
      cases x with
      | inl i => change Sum.inl (r (r i))=_; rw [sq]
      | inr j =>
        change f (out j)=_; dsimp only [out]; split_ifs with h h
        · exact congrArg Sum.inl (marked h)
        · exact congrArg Sum.inl h.choose_spec
        · change out (m _) = _; exact atRep _
    refine ⟨f,fun x => ⟨square x,by rw [square x,factor]; rfl⟩,?_⟩
    intro j; constructor
    · rintro ⟨k,eq⟩ possible; change out j=Sum.inr k at eq; dsimp only [out] at eq
      split_ifs at eq
    · intro lost; change ∃ k,out j=.inr k; dsimp only [out]; split_ifs with rep
      · exact False.elim (lost ⟨rep.choose.val,marked rep⟩)
      · exact ⟨_,rfl⟩
  refine ⟨⟨?_,fun g => ⟨(make g).choose,(make g).choose_spec.1⟩⟩,fun _ h j => force h (.inr j),make⟩
  rintro ⟨f,h⟩; refine ⟨fun i => ?_,?_⟩
  · have e := (h (.inl i)).1; rw [core h, core h] at e; exact (Sum.inl.inj e).symm
  · have choose (b : Bad) : ∃ j,f (.inr j)=.inl b.val ∧ A (.inr j)=r b.val := by
      obtain ⟨x,xv⟩ := onto b.val; obtain ⟨j,hj⟩ := force h x (xv ▸ b.property)
      have e := (h x).1; rw [hj,xv] at e; refine ⟨j,e,?_⟩
      have e' := (h (.inr j)).1; rw [e,core h] at e'; exact (Sum.inl.inj e').symm
    refine ⟨fun b => (choose b).choose,?_,fun b => (choose b).choose_spec.2⟩
    intro b c he; apply Subtype.ext; apply Sum.inl.inj (β:=J)
    change (choose b).choose=(choose c).choose at he
    exact (choose b).choose_spec.1.symm.trans ((congrArg (fun j => f (.inr j)) he).trans
      (choose c).choose_spec.1)

end StepLens
