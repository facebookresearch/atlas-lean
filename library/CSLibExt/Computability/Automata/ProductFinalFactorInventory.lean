/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Factoring a synchronous acceptance observation -/

@[expose] public section
namespace FactorFinal
open Finset

/-- **A final-set pair must reproduce the reference verdict on every common input word.**
The two machines are used for their deterministic runs; the proposed final sets
replace the original accepting predicates.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, runs and accepting states, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
deterministic runs and final states. The observation is local. Defined here. -/
def Fits {A P Q : Type*} (M : DFA A P) (N : DFA A Q) (yes : P × Q → Prop)
    (L : Finset P) (R : Finset Q) :=
  ∀ w,yes (M.eval w,N.eval w) ↔ M.eval w ∈ L ∧ N.eval w ∈ R

open scoped Classical in
/-- **Forced projections and forbidden neighbors count all separate final sets.**
A reachable positive pair forces both endpoints into the respective final sets.
For any chosen left set containing its forced projection, remove right neighbors of
reachable negative pairs. If the forced right projection still fits, every subset of
the remaining optional right states gives one solution. Feasibility itself is tested
at the two forced projections. Unreachable endpoints can contribute free choices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, runs and accepting states, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
finite-state acceptance. The factor count is local. Proved here. -/
theorem inventory {A P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (M : DFA A P) (N : DFA A Q) (yes : P × Q → Prop) :
    let seen := (univ : Finset (P × Q)).filter (fun z => ∃ w,(M.eval w,N.eval w)=z)
    let good := seen.filter yes; let bad := seen.filter (fun z => ¬yes z)
    let left := good.image Prod.fst; let right := good.image Prod.snd
    let room := fun (L : Finset P) => (univ : Finset Q).filter (fun q => ∀ p ∈ L,(p,q) ∉ bad)
    let tables := (univ : Finset (Finset P × Finset Q)).filter (fun z => Fits M N yes z.1 z.2)
    (∀ L R,Fits M N yes L R ↔ left ⊆ L ∧ right ⊆ R ∧ R ⊆ room L) ∧
    ((∃ L R,Fits M N yes L R) ↔ right ⊆ room left) ∧
    tables.card=∑ L : Finset P,if left ⊆ L ∧ right ⊆ room L then
      2^((room L) \ right).card else 0 := by
  classical
  intro seen good bad left right room tables
  have obs w : (M.eval w,N.eval w) ∈ seen := mem_filter.mpr ⟨mem_univ _,w,rfl⟩
  have test (L R) : Fits M N yes L R ↔ left ⊆ L ∧ right ⊆ R ∧ R ⊆ room L := by
    constructor
    · intro h; have pos {z} (m : z ∈ good) : z.1 ∈ L ∧ z.2 ∈ R := by
        obtain ⟨v,y⟩ := mem_filter.mp m; obtain ⟨w,rfl⟩ := (mem_filter.mp v).2
        exact (h w).1 y
      refine ⟨?_,?_,?_⟩
      · intro p pm; obtain ⟨z,m,rfl⟩ := mem_image.mp pm; exact (pos m).1
      · intro q qm; obtain ⟨z,m,rfl⟩ := mem_image.mp qm; exact (pos m).2
      · intro q qm; refine mem_filter.mpr ⟨mem_univ _,?_⟩; intro p pm blocked
        obtain ⟨sn,neg⟩ := mem_filter.mp blocked; obtain ⟨w,e⟩ := (mem_filter.mp sn).2
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact neg ((h w).2 ⟨pm,qm⟩)
    · rintro ⟨l,r,k⟩ w; constructor
      · intro y; have gm : (M.eval w,N.eval w) ∈ good := mem_filter.mpr ⟨obs w,y⟩
        exact ⟨l (mem_image_of_mem _ gm),r (mem_image_of_mem _ gm)⟩
      · rintro ⟨p,q⟩; by_contra neg; exact (mem_filter.mp (k q)).2 _ p (mem_filter.mpr ⟨obs w,neg⟩)
  refine ⟨test,?_,?_⟩
  · constructor
    · rintro ⟨L,R,h⟩; obtain ⟨l,r,k⟩ := (test ..).1 h
      intro q qm
      exact mem_filter.mpr ⟨mem_univ _,fun p pm => (mem_filter.mp (k (r qm))).2 p (l pm)⟩
    · intro k; exact ⟨left,right,(test ..).2 ⟨Subset.rfl,Subset.rfl,k⟩⟩
  · rw [card_eq_sum_card_fiberwise (s:=tables) (t:=univ) (f:=Prod.fst) (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro L _; let fiber := tables.filter (fun z => z.1=L)
    by_cases h : left ⊆ L ∧ right ⊆ room L
    · rw [ite_eq_left h,←card_powerset]; apply card_bij (fun z _ => z.2 \ right)
      · rintro ⟨p,q⟩ m; obtain ⟨tm,rfl⟩ := mem_filter.mp m
        have v := (test ..).1 (mem_filter.mp tm).2
        exact mem_powerset.mpr (sdiff_subset_sdiff_left right v.2.2)
      · rintro ⟨p,q⟩ hm ⟨s,r⟩ hn eq; obtain ⟨tm,rfl⟩ := mem_filter.mp hm
        obtain ⟨tn,e⟩ := mem_filter.mp hn; change s=p at e; subst s; congr 1
        have u := ((test ..).1 (mem_filter.mp tm).2).2.1
        have v := ((test ..).1 (mem_filter.mp tn).2).2.1
        ext i; change q \ right=r \ right at eq
        by_cases im : i ∈ right
        · exact iff_of_true (u im) (v im)
        · have same : i ∈ q \ right ↔ i ∈ r \ right := by rw [eq]
          simpa [im] using same
      · intro b bm; have sub := mem_powerset.mp bm; refine ⟨(L,right ∪ b),?_,?_⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(test ..).2
            ⟨h.1,subset_union_left,union_subset h.2 (sub.trans sdiff_subset)⟩⟩,rfl⟩
        · ext i; simp; grind
    · rw [ite_eq_right h,card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨p,q⟩ m; obtain ⟨tm,eq⟩ := mem_filter.mp m; change p=L at eq; subst p
      have ok : Fits M N yes L q := (mem_filter.mp tm).2
      obtain ⟨l,r,k⟩ := (test ..).1 ok
      exact h ⟨l,r.trans k⟩

end FactorFinal
