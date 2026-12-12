/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Rank-resolved pivot splitting for monotone truth-table completions -/

@[expose] public section
namespace UpsetSplit
open Finset

/-- **An upper table on finite input cells is its set of true cells, closed upward inside them.**
The underlying order may be the Boolean cube order or an induced finite subdomain. In this reading
the true cells $U$ are a subset of the input cells $S$; the condition itself does not require it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.3, Definition 13.7, p. 242, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The book defines monotone Boolean functions. Defined here. -/
abbrev Upper {A : Type*} [Preorder A] (S U : Finset A) := ∀ a ∈ U,∀ b ∈ S,a≤b → b ∈ U

/-- **The rank inventory counts monotone completions with exactly the requested true-cell count.**
Positive and negative observations are assumed to lie in the domain when interpreting
the constraints. All cells are labelled; no circuit implementation is counted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.3, Definition 13.7, p. 242, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text describes monotone truth values. Defined here. -/
def count {A : Type*} [Preorder A] [DecidableEq A] [DecidableLE A]
    (S P N : Finset A) (k : Nat) :=
  ((S.powersetCard k).filter (fun U => Upper S U ∧ P ⊆ U ∧ Disjoint N U)).card

open Classical in
/-- **Positive closure translates the rank and negative closure removes forbidden cells.** Suppose
the upward closure of the positive observations and the downward closure of the negative ones are
disjoint, and at most $k$ cells are forced to be true. Then the count is that of unconstrained upper
tables on the remaining domain, at rank $k$ minus the number of forced cells. Otherwise it is zero.
Without observations, the two possible answers at any cell partition the full rank inventory;
`pivot` below writes them as a smaller-domain zero branch and a shifted-rank one branch.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.3, Definition 13.7, p. 242, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The book defines bitwise monotonicity. Proved here. -/
theorem split {A : Type*} [Preorder A] [DecidableEq A] [DecidableLE A]
    (S P N : Finset A) (pS : P ⊆ S) (nS : N ⊆ S) (k : Nat) :
    let yes := S.filter (fun b => ∃ a ∈ P,a≤b)
    let no := S.filter (fun a => ∃ b ∈ N,a≤b)
    let free := S \ (yes ∪ no)
    count S P N k=(if Disjoint yes no ∧ yes.card≤k then count free ∅ ∅ (k-yes.card) else 0) ∧
    ∀ a ∈ S,count S ∅ ∅ k=count S ∅ {a} k+count S {a} ∅ k := by
  classical
  intro Y Z F
  let family (D pos neg : Finset A) (j : Nat) := (D.powersetCard j).filter
    (fun U => Upper D U ∧ pos ⊆ U ∧ Disjoint neg U)
  have mem (D pos neg U : Finset A) (j) : U ∈ family D pos neg j ↔
      (U ⊆ D ∧ U.card=j) ∧ Upper D U ∧ pos ⊆ U ∧ Disjoint neg U := by simp [family]
  have props {U} (fit : U ∈ family S P N k) : Y ⊆ U ∧ Disjoint Z U := by
    obtain ⟨_,up,ps,ns⟩ := (mem ..).1 fit; constructor
    · intro b bm; obtain ⟨bs,a,am,le⟩ := mem_filter.mp bm; exact up a (ps am) b bs le
    · apply disjoint_left.mpr; intro a am au; obtain ⟨_,b,bm,le⟩ := mem_filter.mp am
      exact disjoint_left.mp ns bm (up a au b (nS bm) le)
  constructor
  · by_cases h : Disjoint Y Z ∧ Y.card≤k
    · rw [ite_eq_left h]; change (family S P N k).card=(family F ∅ ∅ (k-Y.card)).card
      have lift (V) (v : V ∈ family F ∅ ∅ (k-Y.card)) : V ∪ Y ∈ family S P N k := by
        obtain ⟨⟨sub,sz⟩,up,_,_⟩ := (mem ..).1 v; rw [mem]; have yS : Y ⊆ S := filter_subset ..
        have subS : V ⊆ S := sub.trans (sdiff_subset ..)
        have dis : Disjoint V Y := by
          apply disjoint_left.mpr; intro a va ya
          exact (mem_sdiff.mp (sub va)).2 (mem_union_left _ ya)
        refine ⟨⟨union_subset subS yS,by rw [card_union_of_disjoint dis,sz]; omega⟩,?_,?_,?_⟩
        · intro a am b bs le; rcases mem_union.mp am with av|ay
          · by_cases byes : b ∈ Y
            · exact mem_union_right _ byes
            · have bz : b ∉ Z := by
                intro bno; obtain ⟨_,n,nn,bn⟩ := mem_filter.mp bno
                have an : a ∈ Z := mem_filter.mpr ⟨subS av,n,nn,le_trans le bn⟩
                have := sub av; simp_all [F]
              exact mem_union_left _ (up a av b (by simp [F,bs,byes,bz]) le)
          · obtain ⟨_,p,pp,pa⟩ := mem_filter.mp ay
            exact mem_union_right _ (mem_filter.mpr ⟨bs,p,pp,le_trans pa le⟩)
        · exact fun p pm => mem_union_right _ (mem_filter.mpr ⟨pS pm,p,pm,le_rfl⟩)
        · apply disjoint_left.mpr; intro n nm inn
          have nz : n ∈ Z := mem_filter.mpr ⟨nS nm,n,nm,le_rfl⟩
          rcases mem_union.mp inn with vn|yn
          · have := sub vn; simp_all [F]
          · exact disjoint_left.mp h.1 yn nz
      have lower (U) (m : U ∈ family S P N k) : U \ Y ∈ family F ∅ ∅ (k-Y.card) := by
        obtain ⟨ys,dis⟩ := props m; obtain ⟨⟨sub,sz⟩,up,_,_⟩ := (mem ..).1 m
        rw [mem]
        refine ⟨⟨?_,by rw [card_sdiff_of_subset ys,sz]⟩,?_,empty_subset _,disjoint_empty_left _⟩
        · intro a am; obtain ⟨au,ay⟩ := mem_sdiff.mp am; have az := disjoint_left.mp dis
          simp only [F,mem_sdiff,mem_union]; grind
        · intro a am b bm le; obtain ⟨au,_⟩ := mem_sdiff.mp am; obtain ⟨bs,not⟩ := mem_sdiff.mp bm
          exact mem_sdiff.mpr ⟨up a au b bs le,fun y => not (mem_union_left _ y)⟩
      apply card_bij' (fun U _ => U \ Y) (fun V _ => V ∪ Y) lower lift
      · intro U m; exact sdiff_union_of_subset (props m).1
      · intro V m; have sub := ((mem ..).1 m).1.1; ext a; simp only [mem_sdiff,mem_union]
        have imp : a ∈ V → a ∉ Y := fun av ay => (mem_sdiff.mp (sub av)).2 (mem_union_left _ ay)
        tauto
    · rw [ite_eq_right h]; change (family S P N k).card=0; rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro U m; obtain ⟨ys,d⟩ := props m; obtain ⟨⟨_,sz⟩,_,_,_⟩ := (mem ..).1 m
      exact h ⟨(d.mono_right ys).symm,sz ▸ card_le_card ys⟩
  · intro a _; let G := family S ∅ ∅ k
    have union : G=family S ∅ {a} k ∪ family S {a} ∅ k := by ext U; simp [G,mem]; grind
    have dis : Disjoint (family S ∅ {a} k) (family S {a} ∅ k) := by
      apply disjoint_left.mpr; intro U neg pos; simp [mem] at neg pos; tauto
    change G.card=_; rw [union,card_union_of_disjoint dis]; rfl

/-- **A pivot gives an explicit two-way recurrence on smaller residual domains.**
With no pending observations, the zero branch removes all predecessors of the pivot and
keeps the same rank. The one branch removes all successors and pays for every one of them.
Both removals include the pivot itself. Too small a rank makes the one branch impossible.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.3, Definition 13.7, p. 242, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The book defines Boolean monotonicity. Proved here. -/
theorem pivot {A : Type*} [Preorder A] [DecidableEq A] [DecidableLE A] (S : Finset A)
    (a : A) (ha : a ∈ S) (k : Nat) :
    let lo := S.filter (· ≤ a)
    let hi := S.filter (a ≤ ·)
    count S ∅ ∅ k=count (S \ lo) ∅ ∅ k+
      (if hi.card≤k then count (S \ hi) ∅ ∅ (k-hi.card) else 0) := by
  classical
  intro lo hi
  have single : {a} ⊆ S := singleton_subset_iff.mpr ha
  have z := (split S ∅ {a} (empty_subset _) single k).1
  have o := (split S {a} ∅ single (empty_subset _) k).1
  have total := (split S ∅ ∅ (empty_subset _) (empty_subset _) k).2 a ha
  rw [total,z,o]; simp [lo,hi]

end UpsetSplit
