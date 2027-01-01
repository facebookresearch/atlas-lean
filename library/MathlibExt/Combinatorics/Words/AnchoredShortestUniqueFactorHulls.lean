/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Shortest unique occurrences covering a text position -/

@[expose] public section
namespace UniqueHull
open Finset

/-- **A unique interval spells a nonempty factor seen at no other legal starting position.**
Intervals use an exclusive right end. A second occurrence may overlap the first.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed contiguous factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed contiguous substrings. Defined here. -/
def Unique {A : Type*} (w : Nat → A) (n : Nat) (e : Nat × Nat) :=
  e.1 < e.2 ∧ e.2≤n ∧ ∀ j,j+(e.2-e.1)≤n → (∀ k < e.2-e.1,w (j+k)=w (e.1+k)) → j=e.1

/-- **One interval contains another when its left and right endpoints enclose the other pair.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed contiguous factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
positions and substring endpoints. Defined here. -/
def Inside (u v : Nat × Nat) := v.1≤u.1 ∧ u.2≤v.2

open scoped Classical in
/-- **The shortest unique factors at an anchor are precisely the shortest hulls of minimal ones.**
A minimal unique interval ceases to be unique upon shortening either endpoint. Such
intervals cannot contain one another and in particular have distinct starts. For any
position, extend a minimal interval only as far as needed to cover that position.
The least of the resulting lengths is the true minimum over all unique factors
covering it; every tied optimum is one of those hulls.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed contiguous factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
factors. The anchored optimality assertion is local. Proved here. -/
theorem anchored {A : Type*} (w : Nat → A) (n p : Nat) (pn : p < n) :
    let U := ((range (n+1)) ×ˢ range (n+1)).filter (Unique w n)
    let C := U.filter (fun e => ∀ d ∈ U,Inside d e → d=e)
    let hull := fun e : Nat × Nat => (min e.1 p,max e.2 (p+1))
    let length := fun e : Nat × Nat => e.2-e.1
    let F := U.filter (fun e => e.1≤p ∧ p < e.2)
    (∀ e ∈ U,e ∈ C ↔ ¬Unique w n (e.1+1,e.2) ∧ ¬Unique w n (e.1,e.2-1)) ∧
    (Set.InjOn (Prod.fst : Nat × Nat → Nat) (C : Set (Nat × Nat))) ∧
    ∃ best,IsLeast ((F.image length : Finset Nat) : Set Nat) best ∧
      F.filter (fun e => length e=best)=(C.image hull).filter (fun e => length e=best) := by
  classical
  intro U C hull length F
  have um (e) : e ∈ U ↔ Unique w n e := by
    simp only [U,mem_filter,mem_product,mem_range,and_iff_right_iff_imp]
    intro h; have := h.1; have := h.2.1; omega
  have upward {u v} (uni : Unique w n u) (sub : Inside u v) (bd : v.2≤n) : Unique w n v := by
    obtain ⟨lt,h,test⟩ := uni; obtain ⟨a,b⟩ := sub
    refine ⟨by omega,bd,?_⟩; intro j len same
    have e := test (j+(u.1-v.1)) (by omega) (by
      intro k kl; have t := same (u.1-v.1+k) (by omega)
      convert t using 1 <;> congr 1 <;> omega); omega
  have cm (e) : e ∈ C ↔ e ∈ U ∧ ∀ d ∈ U,Inside d e → d=e := mem_filter
  have find {e} (em : e ∈ U) : ∃ d ∈ C,Inside d e := by
    let S := U.filter (fun d => Inside d e)
    obtain ⟨d,dm,least⟩ := exists_min_image S length ⟨e,mem_filter.mpr ⟨em,le_rfl,le_rfl⟩⟩
    obtain ⟨du,sub⟩ := mem_filter.mp dm; refine ⟨d,(cm _).2 ⟨du,?_⟩,sub⟩; intro x xm xs
    have g := least x (mem_filter.mpr ⟨xm,sub.1.trans xs.1,xs.2.trans sub.2⟩)
    have dx := ((um _).1 xm).1; dsimp [length] at g; apply Prod.ext <;> obtain ⟨a,b⟩ := xs <;> omega
  have trim (e) (eu : e ∈ U) : e ∈ C ↔ ¬Unique w n (e.1+1,e.2) ∧ ¬Unique w n (e.1,e.2-1) := by
    have h := (um _).1 eu; constructor
    · intro m; obtain ⟨_,prop⟩ := (cm _).1 m; constructor
      · intro u; have eq := prop _ ((um _).2 u) ⟨by simp,le_rfl⟩
        have := congrArg Prod.fst eq; simp at this
      · intro u; have eq := prop _ ((um _).2 u) ⟨le_rfl,by simp⟩
        have := congrArg Prod.snd eq; simp at this; have := h.1; omega
    · rintro ⟨left,right⟩; apply (cm _).2; refine ⟨eu,?_⟩; intro d dm in'
      obtain ⟨a,b⟩ := in'; have du := (um _).1 dm
      by_cases le : e.1 < d.1; · exact (left (upward du ⟨by omega,b⟩ h.2.1)).elim
      by_cases re : d.2 < e.2
      · exact (right (upward du ⟨a,by omega⟩ (by have := h.2.1; omega))).elim
      exact Prod.ext (by omega) (by omega)
  have inj : Set.InjOn (Prod.fst : Nat × Nat → Nat) (C : Set (Nat × Nat)) := by
    intro x xm y ym eq; rcases le_total x.2 y.2 with le|le
    · exact ((cm _).1 ym).2 x ((cm _).1 xm).1 ⟨eq.ge,le⟩
    · exact (((cm _).1 xm).2 y ((cm _).1 ym).1 ⟨eq.le,le⟩).symm
  have hsub (e) (ec : e ∈ C) : hull e ∈ F := by
    have u := (um _).1 ((cm _).1 ec).1; refine mem_filter.mpr ⟨(um _).2 (upward u ?_ ?_),?_⟩ <;>
      dsimp [hull,Inside] <;> have := u.2.1 <;> omega
  have full : (0,n) ∈ F := by
    refine mem_filter.mpr ⟨(um _).2 ⟨by omega,le_rfl,?_⟩,by simp [pn]⟩
    intro j le _; simp at le; omega
  obtain ⟨e,em,least⟩ := exists_min_image F length ⟨_,full⟩
  refine ⟨trim,inj,length e,⟨mem_image_of_mem _ em,?_⟩,?_⟩
  · intro k km; obtain ⟨a,am,rfl⟩ := mem_image.mp km; exact least a am
  · ext x; simp only [mem_filter,mem_image]; constructor
    · rintro ⟨xm,eq⟩; obtain ⟨xu,pl,pr⟩ := mem_filter.mp xm; obtain ⟨d,dc,ds⟩ := find xu
      have h := least (hull d) (hsub d dc); refine ⟨⟨d,dc,?_⟩,eq⟩
      have xd := ((um _).1 xu).1; obtain ⟨a,b⟩ := ds; dsimp [length,hull] at eq h ⊢
      apply Prod.ext <;> omega
    · rintro ⟨⟨d,dc,rfl⟩,eq⟩; exact ⟨hsub d dc,eq⟩

end UniqueHull
