/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Completing partial rooted-triplet requirements -/

@[expose] public section
namespace TripletSplit
open Finset

/-- **A root cut must keep the paired tips of every still-active triple on the same side.**
The active requirements are those whose three tips lie in the current set. The
third tip may be on either side: if it stays with the first two, the requirement
continues in that child.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. This tip-cut condition is local. Defined here. -/
def Closed {I : Type*} (T : I → I → I → Prop) (S L : Finset I) :=
  ∀ a ∈ S,∀ b ∈ S,∀ c ∈ S,T a b c → (a ∈ L ↔ b ∈ L)

/-- **A realization recursively separates a nonempty set into two permissible child sets.**
A singleton is a leaf. Throughout, a requested pair and the third tip in a triple
are understood to be distinct named tips.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered binary forks. The partial-constraint derivations are local. Defined here. -/
inductive Realizes {I : Type*} [DecidableEq I] (T : I → I → I → Prop) : Finset I → Prop where
  | tip (a : I) : Realizes T {a}
  | fork {A B : Finset I} (dis : Disjoint A B) (cut : Closed T (A ∪ B) A)
      (left : Realizes T A) (right : Realizes T B) : Realizes T (A ∪ B)

/-- **For a finite nonempty tip set, a parse exists exactly when no subset of two or more tips
is forced to stay connected.**
On each subset join the paired endpoints of a requirement if its third tip also
belongs to that subset. A positive instance admits a cut into two nonempty sides
without crossing any such edge on *every* subset of size at least two. Conversely
these hereditary cuts suffice for one global binary parse. Checking only the full
tip set would miss a contradictory smaller subset.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse structure. For the classical criterion: Aho, Sagiv, Szymanski and
Ullman, "Inferring a tree from lowest common ancestors with an application to the optimization
of relational expressions" (1981) (not read; unverified). Proved here. -/
theorem compatible {I : Type*} [DecidableEq I] (T : I → I → I → Prop) (S : Finset I) :
    Realizes T S ↔ S.Nonempty ∧ ∀ U ⊆ S,2 ≤ U.card →
      ∃ A ⊆ U,A.Nonempty ∧ (U \ A).Nonempty ∧ Closed T U A := by
  constructor
  · intro tree; induction tree with
    | tip a => refine ⟨by simp,?_⟩; intro U sub large; have := card_le_card sub; simp at this; omega
    | @fork A B dis cut l r hl hr =>
      refine ⟨hl.1.mono subset_union_left,?_⟩; intro U sub large
      by_cases ua : U ⊆ A; · exact hl.2 U ua large
      by_cases ub : U ⊆ B; · exact hr.2 U ub large
      obtain ⟨a,am,an⟩ := not_subset.mp ub; obtain ⟨b,bm,bn⟩ := not_subset.mp ua
      have aa : a ∈ A := (mem_union.mp (sub am)).resolve_right an
      refine ⟨U ∩ A,inter_subset_left,⟨a,mem_inter.mpr ⟨am,aa⟩⟩,⟨b,mem_sdiff.mpr ⟨bm,?_⟩⟩,?_⟩
      · exact fun m => bn (mem_inter.mp m).2
      · intro x xm y ym z zm req; have e := cut x (sub xm) y (sub ym) z (sub zm) req
        simp only [mem_inter,xm,ym,true_and]; exact e
  · rintro ⟨pos,allCuts⟩; induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases one : S.card=1
      · obtain ⟨a,rfl⟩ := card_eq_one.mp one; exact .tip a
      have large : 2≤S.card := by have := card_pos.mpr pos; omega
      obtain ⟨A,sub,am,bm,cut⟩ := allCuts S Subset.rfl large; let B := S \ A
      have bs : B ⊆ S := sdiff_subset
      have ae : A ⊂ S := (ssubset_iff_of_subset sub).2 (by
        obtain ⟨i,m⟩ := bm; exact ⟨i,(mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)
      have be : B ⊂ S := (ssubset_iff_of_subset bs).2 (by
        obtain ⟨i,m⟩ := am; exact ⟨i,sub m,fun z => (mem_sdiff.mp z).2 m⟩)
      have eq : A ∪ B=S := union_sdiff_of_subset sub
      have ca := ih A ae am (fun U u k => allCuts U (u.trans sub) k)
      have cb := ih B be bm (fun U u k => allCuts U (u.trans bs) k)
      exact eq ▸ Realizes.fork disjoint_sdiff_self_right (eq ▸ cut) ca cb

end TripletSplit
