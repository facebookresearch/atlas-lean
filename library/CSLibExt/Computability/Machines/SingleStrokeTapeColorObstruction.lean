/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # One interval stroke per tape color -/

@[expose] public section
namespace StrokeOrder
open Finset

/-- **A color's hull contains every cell between two final occurrences of that color.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed tape cells. The stroke hull is local. Defined here. -/
def Hull {A : Type*} {n : Nat} (w : Fin n → A) (a : A) (i : Fin n) :=
  ∃ l r,l ≤ i ∧ i ≤ r ∧ w l=a ∧ w r=a

/-- **A one-stroke plan gives each color an interval and an execution time.**
`printable` separately requires injectivity for serial orders.
Empty strokes for unused colors do not affect the result. Each requested cell is
covered by its own color, and every differently colored stroke covering it is older.
This is the last-writer condition from a blank initial tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
addressed cells and writes. The interval plan is local. Defined here. -/
def Prints {A : Type*} {n : Nat} (w : Fin n → A) (time : A → Nat) :=
  ∃ S : A → Set (Fin n),(∀ a l i r,l ∈ S a → r ∈ S a → l ≤ i → i ≤ r → i ∈ S a) ∧
    (∀ i,i ∈ S (w i)) ∧ ∀ a i,i ∈ S a → a≠w i → time a < time (w i)

/-- **One stroke per color suffices exactly when no four ordered cells alternate two colors.**
For any fixed serial order it suffices to test the minimal hull intervals. In the
absence of an alternation every differently colored cell inside a hull has its own
entire hull strictly inside that hull. Sorting by decreasing hull size, with arbitrary
tie-breaking, therefore produces a printing order. An alternating subsequence forces
two opposite strict time inequalities and is impossible.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed cells. The minimal-hull order and obstruction are local. Proved here. -/
theorem printable {A : Type*} [Finite A] {n : Nat} (w : Fin n → A) :
    let free := ¬∃ i j k l : Fin n,i < j ∧ j < k ∧ k < l ∧ w i=w k ∧ w j=w l ∧ w i≠w j
    (∀ t,Prints w t ↔ ∀ a i,Hull w a i → a≠w i → t a < t (w i)) ∧
      ((∃ t,Function.Injective t ∧ Prints w t) ↔ free) := by
  classical
  let _ := Fintype.ofFinite A
  intro free
  have self (i) : Hull w (w i) i := ⟨i,i,le_rfl,le_rfl,rfl,rfl⟩
  have law t : Prints w t ↔ ∀ a i,Hull w a i → a≠w i → t a < t (w i) := by
    constructor
    · rintro ⟨S,interval,own,latest⟩ a i ⟨l,r,lo,hi,wl,wr⟩ ne
      apply latest a i _ ne; exact interval _ _ _ _ (wl ▸ own l) (wr ▸ own r) lo hi
    · intro h; refine ⟨fun a => {i | Hull w a i},?_,self,h⟩
      rintro a l i r ⟨p,_,pl,_,wp,_⟩ ⟨_,q,_,rq,_,wq⟩ li ir
      exact ⟨p,q,pl.trans li,ir.trans rq,wp,wq⟩
  refine ⟨law,⟨?_,?_⟩⟩
  · rintro ⟨t,_,plan⟩ ⟨i,j,k,l,ij,jk,kl,eq₁,eq₂,ne⟩; have h := (law t).1 plan
    have a := h (w i) j ⟨i,k,ij.le,jk.le,rfl,eq₁.symm⟩ ne
    have b := h (w j) k ⟨j,l,jk.le,kl.le,rfl,eq₂.symm⟩ (by grind); grind
  · intro no
    let span (a : A) := univ.filter (Hull w a)
    have nesting {a i} (inside : Hull w a i) (ne : a≠w i) : span (w i) ⊂ span a := by
      obtain ⟨l,r,li,ir,wl,wr⟩ := inside
      have lt : l < i := lt_of_le_of_ne li (fun e => ne (wl ▸ congrArg w e))
      have rt : i < r := lt_of_le_of_ne ir (fun e => ne (wr ▸ (congrArg w e).symm))
      have within {j} (same : w j=w i) : l < j ∧ j < r := by
        constructor
        · by_contra! bad; have jl : j < l := lt_of_le_of_ne bad (fun e => by subst j; grind)
          exact no ⟨j,l,i,r,jl,lt,rt,same,wl.trans wr.symm,by grind⟩
        · by_contra! bad; have rj : r < j := lt_of_le_of_ne bad (fun e => by subst j; grind)
          exact no ⟨l,i,r,j,lt,rt,rj,wl.trans wr.symm,same.symm,by grind⟩
      have inner (j) (m : j ∈ span (w i)) : l < j ∧ j < r := by
        obtain ⟨p,q,pj,jq,wp,wq⟩ := (mem_filter.mp m).2
        exact ⟨(within wp).1.trans_le pj,jq.trans_lt (within wq).2⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro j m; obtain ⟨lo,hi⟩ := inner j m
        exact mem_filter.mpr ⟨mem_univ _,l,r,lo.le,hi.le,wl,wr⟩
      · intro e; have lm : l ∈ span a := mem_filter.mpr ⟨mem_univ _,wl ▸ self l⟩
        exact (lt_irrefl l) (inner l (e ▸ lm)).1
    let N := Fintype.card A+1; let index := Fintype.equivFin A
    let weight := fun a => n-(span a).card; let t := fun a => weight a*N+(index a).val
    have strict {a b} (le : weight a < weight b) : t a < t b := by
      have h := Nat.mul_le_mul_right N (show weight a+1 ≤ weight b from le)
      rw [Nat.add_mul,one_mul] at h; have stop : (index a).val < N := by dsimp [N]; omega
      dsimp only [t]; omega
    refine ⟨t,?_,(law _).2 ?_⟩
    · intro a b e; have eq : weight a=weight b := by
        rcases lt_trichotomy (weight a) (weight b) with l|r|l
        · exact ((strict l).ne e).elim
        · exact r
        · exact ((strict l).ne e.symm).elim
      apply index.injective; apply Fin.ext; dsimp only [t] at e; rw [eq] at e; omega
    · intro a i m ne; apply strict; have h := card_lt_card (nesting m ne)
      have cap := card_le_univ (span a); simp only [Fintype.card_fin] at cap; dsimp [weight]; omega

end StrokeOrder
