/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact block sensitivity on each layer of a symmetric function -/

@[expose] public section
namespace LayerPacking
open Finset

/-- **Flipping a block exchanges its selected ones for its selected zeros.**
The inputs and blocks are represented by finite sets of coordinates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.4, Definition 11.19, block sensitivity, p. 217,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines simultaneous bit
flips. Defined here. -/
def flip {I : Type*} [DecidableEq I] (S B : Finset I) := (S \ B) ∪ (B \ S)

private theorem groups {I : Type*} (S : Finset I) (d : Nat) (pos : 0 < d) :
    ∃ P : Finset (Finset I),(P : Set (Finset I)).PairwiseDisjoint id ∧
      (∀ b ∈ P,b ⊆ S ∧ b.card=d) ∧ P.card=S.card/d := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with | ind n ih =>
    by_cases h : d ≤ S.card
    · obtain ⟨b,bs,bd⟩ := exists_subset_card_eq h
      have m : (S \ b).card=S.card-d := by rw [card_sdiff_of_subset bs,bd]
      obtain ⟨P,sep,ok,sz⟩ := ih _ (by omega) (S \ b) rfl
      have non : b.Nonempty := card_pos.mp (by omega)
      have dis {c} (cm : c ∈ P) : Disjoint b c := by
        apply disjoint_left.mpr; intro x xb xc; exact (mem_sdiff.mp ((ok _ cm).1 xc)).2 xb
      have fresh : b ∉ P := fun bm => by obtain ⟨x,xm⟩ := non; exact disjoint_left.mp (dis bm) xm xm
      refine ⟨insert b P,?_,?_,?_⟩
      · intro x xm y ym ne; rcases mem_insert.mp xm with ex|px
        · subst x; rcases mem_insert.mp ym with ey|py
          · exact (ne ey.symm).elim
          · exact dis py
        · rcases mem_insert.mp ym with ey|py
          · subst y; exact (dis px).symm
          · exact sep px py ne
      · intro c cm; rcases mem_insert.mp cm with rfl|cm; · exact ⟨bs,bd⟩
        exact ⟨(ok _ cm).1.trans sdiff_subset,(ok _ cm).2⟩
      · rw [card_insert_of_notMem fresh,sz,m,←n]; exact (Nat.div_eq_sub_div pos h).symm
    · refine ⟨∅,by simp,by simp,?_⟩; rw [←n,Nat.div_eq_of_lt (by omega)]; rfl

private theorem capacity {I : Type*} [DecidableEq I] (S : Finset I) (P : Finset (Finset I))
    (d : Nat) (pos : 0 < d) (sep : (P : Set (Finset I)).PairwiseDisjoint id)
    (weight : ∀ b ∈ P, d ≤ (b ∩ S).card) : P.card ≤ S.card/d := by
  have dis : (P : Set (Finset I)).PairwiseDisjoint (fun b => b ∩ S) := by
    intro x xm y ym ne; exact (sep xm ym ne).mono inter_subset_left inter_subset_left
  have le : P.biUnion (fun b => b ∩ S) ⊆ S := by
    intro i m; obtain ⟨b,_,im⟩ := mem_biUnion.mp m; exact (mem_inter.mp im).2
  have n := card_le_card le; rw [card_biUnion dis] at n
  have z := sum_le_sum (s:=P) (f:=fun _ => d) (fun b bm => weight b bm)
  simp only [sum_const,smul_eq_mul] at z; exact (Nat.le_div_iff_mul_le pos).2 (z.trans n)

/-- **Nearest opposite values below and above the current weight determine block sensitivity.**
A symmetric Boolean function is supplied by its values on Hamming weights. Divide
the number of ones by the downward gap and the number of zeros by the upward gap,
rounding both down. Their sum is the maximum size of a pairwise disjoint family of
sensitive blocks, and an actual family attains it. A missing direction uses a gap
one larger than the available population, so contributes zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.4, Definition 11.19, block sensitivity, p. 217,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines block sensitivity.
The exact layer formula is local. Proved here. -/
theorem optimum {I : Type*} [Fintype I] [DecidableEq I] (f : Nat → Bool) (s : Finset I) :
    let k := s.card; let m := sᶜ.card
    let D := insert (k+1) ((range (k+1)).filter (fun d => f (k-d)≠f k))
    let U := insert (m+1) ((range (m+1)).filter (fun d => f (k+d)≠f k))
    let d := D.min' (insert_nonempty ..); let u := U.min' (insert_nonempty ..)
    let sens := fun b : Finset I => f (flip s b).card≠f k
    IsGreatest {a | ∃ P : Finset (Finset I),(P : Set (Finset I)).PairwiseDisjoint id ∧
      (∀ b ∈ P,sens b) ∧ P.card=a} (k/d+m/u) := by
  classical
  intro k m D U d u sens
  have dm : d ∈ D := min'_mem ..; have um : u ∈ U := min'_mem ..
  have pd : 0 < d := by
    by_contra! e; have t : d=0 := by omega
    have v : 0 ∈ D := t ▸ dm; simp [D] at v
  have pu : 0 < u := by
    by_contra! e; have t : u=0 := by omega
    have v : 0 ∈ U := t ▸ um; simp [U] at v
  have card (b : Finset I) : (flip s b).card=k-(b ∩ s).card+(b ∩ sᶜ).card := by
    have dif : s \ b=s \ (b ∩ s) := by ext; simp
    have other : b \ s=b ∩ sᶜ := by ext; simp
    rw [flip,card_union_of_disjoint (by apply disjoint_left.mpr; simp; tauto),dif,
      card_sdiff_of_subset inter_subset_right,other]
  constructor
  · obtain ⟨P,dp,ps,pc⟩ := groups s d pd; obtain ⟨Q,dq,qs,qc⟩ := groups sᶜ u pu
    have dis {b c} (bm : b ∈ P) (cm : c ∈ Q) : Disjoint b c := by
      apply disjoint_left.mpr; intro i ib ic; exact mem_compl.mp ((qs _ cm).1 ic) ((ps _ bm).1 ib)
    have sets : Disjoint P Q := by
      apply disjoint_left.mpr; intro b bm cm
      obtain ⟨i,im⟩ := card_pos.mp (by rw [(ps _ bm).2]; exact pd)
      exact disjoint_left.mp (dis bm cm) im im
    refine ⟨P ∪ Q,?_,?_,by rw [card_union_of_disjoint sets,pc,qc]⟩
    · intro b bm c cm ne; rcases mem_union.mp bm with l|r <;> rcases mem_union.mp cm with t|v
      · exact dp l t ne
      · exact dis l v
      · exact (dis t r).symm
      · exact dq r v ne
    · intro b bm; dsimp [sens]; rw [card]; rcases mem_union.mp bm with pm|qm
      · obtain ⟨bs,bd⟩ := ps _ pm; have cap := card_le_card bs
        have h : d≠k+1 := by dsimp [k]; omega
        have f0 := (mem_filter.mp ((mem_insert.mp dm).resolve_left h)).2
        have z : b ∩ sᶜ=∅ := by ext i; simp; grind
        simpa [inter_eq_left.mpr bs,z,bd] using f0
      · obtain ⟨bs,bd⟩ := qs _ qm; have cap := card_le_card bs
        have h : u≠m+1 := by dsimp [m]; omega
        have f0 := (mem_filter.mp ((mem_insert.mp um).resolve_left h)).2
        have z : b ∩ s=∅ := by ext i; simp; grind [mem_compl]
        simpa [inter_eq_left.mpr bs,z,bd] using f0
  · rintro a ⟨P,sep,all',rfl⟩
    let L := P.filter (fun b => (flip s b).card < k); let R := P \ L
    have ds {X : Finset (Finset I)} (sub : X ⊆ P) : (X : Set (Finset I)).PairwiseDisjoint id :=
      fun _ xm _ ym ne => sep (sub xm) (sub ym) ne
    have l := capacity s L d pd (ds (filter_subset ..)) (by
      intro b bm; obtain ⟨bp,lt⟩ := mem_filter.mp bm; have flip' := all' b bp
      have z : k-(flip s b).card ∈ D := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_range.mpr (by omega),by convert flip' using 1; congr 1; omega⟩)
      have low := min'_le D _ z; change d ≤ _ at low; have e := card b; omega)
    have r := capacity sᶜ R u pu (ds sdiff_subset) (by
      intro b bm; obtain ⟨bp,nl⟩ := mem_sdiff.mp bm; have flip' := all' b bp
      have lo : k≤(flip s b).card := by by_contra! h; exact nl (mem_filter.mpr ⟨bp,h⟩)
      have limit := card_le_univ (flip s b); have pop : k+m=Fintype.card I := by simp [k,m]
      have z : (flip s b).card-k ∈ U := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_range.mpr (by omega),by convert flip' using 1; congr 1; omega⟩)
      have low := min'_le U _ z; change u ≤ _ at low; have e := card b; omega)
    have sum : R.card=P.card-L.card := card_sdiff_of_subset (filter_subset ..)
    have sub := card_le_card (show L ⊆ P from filter_subset ..); dsimp only [k,m] at *; omega

end LayerPacking
