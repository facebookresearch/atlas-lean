/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Tree survival from the pairwise connection table -/

@[expose] public section
namespace TreeSurvival
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Each nonroot site appends its own incoming edge to the path of its parent.**
Paths are sets of named edges. Along a parent step the path size decreases by one,
so these data cannot hide a cycle. The root has no incoming edge.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite computation
paths. This tree model is local. Defined here. -/
def Layout (o : I) (A : I → Finset I) (p : I → I) :=
  A o=∅ ∧ p o=o ∧ ∀ i,i ≠ o → i ∉ A (p i) ∧ A i=insert i (A (p i))

/-- **Two named sites remain connected when every edge used in exactly one root path survives.**
Independent retentions multiply. Shared edges lie above the fork and need not survive
for the two sites to remain connected to one another.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite random choices.
The path-product observable is local. Defined here. -/
def pair (A : I → Finset I) (w : I → ℚ) (i j : I) :=
  (∏ e ∈ A i \ A j,w e)*(∏ e ∈ A j \ A i,w e)

/-- **For a known root and independently surviving edges with survival probabilities
strictly between zero and one, the complete connection table identifies the rooted
paths, parents and nonroot edge rates.**
A nonroot vertex lies on another site's root path exactly when the product of its
root connection and the pair connection equals the latter site's root connection.
Otherwise that product is strictly smaller. This recovers every path. Removing the
incoming edge identifies its parent, and the direct pair reading is the edge rate.
The unused root weight is not determined.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the finite random
model. The topology and rate inverse are local. Proved here. -/
theorem identify (o : I) (A B : I → Finset I) (p q : I → I) (w v : I → ℚ)
    (L : Layout o A p) (K : Layout o B q)
    (hw : ∀ i, 0 < w i ∧ w i < 1) (hv : ∀ i, 0 < v i ∧ v i < 1) :
    (∀ i j,i ∈ A j ↔ i ≠ o ∧ pair A w o i*pair A w i j=pair A w o j) ∧
      ((∀ i j,pair A w i j=pair B v i j) ↔ A=B ∧ p=q ∧ ∀ i,i ≠ o → w i=v i) := by
  classical
  have shape {U par} (l : Layout o U par) (j) : ∀ i ∈ U j,
      i ≠ o ∧ U i ⊆ U j ∧ (i=j ∨ (U i).card<(U j).card) := by
    generalize h : (U j).card=k
    induction k using Nat.strong_induction_on generalizing j with | ind k ih =>
      intro i im; by_cases jo : j=o
      · subst j; simp [l.1] at im
      · obtain ⟨miss,step⟩ := l.2.2 j jo; rw [step] at im; rcases mem_insert.mp im with rfl|old
        · exact ⟨jo,Subset.rfl,Or.inl rfl⟩
        · have size := congrArg Finset.card step; rw [card_insert_of_notMem miss] at size
          obtain ⟨ni,sub,_⟩ := ih _ (by omega) (par j) rfl i old
          exact ⟨ni,step ▸ sub.trans (subset_insert ..),Or.inr (by have := card_le_card sub; omega)⟩
  have key {U par} (l : Layout o U par) {a b} (eq : U a=U b) : a=b := by
    by_contra ne; have member i (h : i≠o) : i ∈ U i := (l.2.2 i h).2 ▸ mem_insert_self ..
    by_cases ao : a=o
    · have bo : b≠o := fun h => ne (ao.trans h.symm)
      have h := member b bo; rw [←eq,ao,l.1] at h; exact notMem_empty _ h
    · have h := (shape l b a (eq ▸ member a ao)).2.2.resolve_left ne; rw [eq] at h; omega
  have ancestor {U par} (l : Layout o U par) {u : I → ℚ} (hu : ∀ i,0<u i ∧ u i<1) i j :
      i ∈ U j ↔ i ≠ o ∧ pair U u o i*pair U u i j=pair U u o j := by
    let S := U i; let T := U j; let a := ∏ e ∈ S \ T,u e; let b := ∏ e ∈ T \ S,u e
    let c := ∏ e ∈ S ∩ T,u e
    have splitS : (∏ e ∈ S,u e)=a*c := by
      have d : S \ (S ∩ T)=S \ T := by ext; simp
      simpa only [a,c,d] using (prod_sdiff (f:=u) (inter_subset_left (s₁:=S) (s₂:=T))).symm
    have splitT : (∏ e ∈ T,u e)=b*c := by
      have d : T \ (S ∩ T)=T \ S := by ext; simp
      simpa only [b,c,d] using (prod_sdiff (f:=u) (inter_subset_right (s₁:=S) (s₂:=T))).symm
    have mult : pair U u o i*pair U u i j=pair U u o j ↔ a=1 := by
      simp only [pair,l.1,empty_sdiff,prod_empty,sdiff_empty,one_mul]; change _*(a*b)=_ ↔ _
      rw [splitS,splitT]; have pb : 0<b := prod_pos (fun e _ => (hu e).1)
      have pc : 0<c := prod_pos (fun e _ => (hu e).1)
      have pa : 0<a := prod_pos (fun e _ => (hu e).1)
      constructor
      · intro eq; have z : (b*c)*(a*a-1)=0 := by linear_combination eq
        have aa := (mul_eq_zero.mp z).resolve_left (mul_pos pb pc).ne'; nlinarith
      · intro h; rw [h]; ring
    have size (E : Finset I) : (∏ e ∈ E,u e) ≤ 1 ∧ ((∏ e ∈ E,u e)=1 ↔ E=∅) := by
      induction E using Finset.induction_on with
      | empty => simp
      | insert e E miss ih =>
        have positive : 0<∏ j ∈ E,u j := prod_pos (fun j _ => (hu j).1)
        have strict : u e*(∏ j ∈ E,u j)<1 :=
          (mul_lt_mul_of_pos_right (hu e).2 positive).trans_le (by simpa using ih.1)
        simp only [prod_insert miss,insert_ne_empty,iff_false]; exact ⟨strict.le,strict.ne⟩
    rw [mult,(size (S \ T)).2,sdiff_eq_empty_iff_subset]; constructor
    · intro m; exact ⟨(shape l j i m).1,(shape l j i m).2.1⟩
    · rintro ⟨ni,sub⟩; apply sub; change i ∈ U i; rw [(l.2.2 i ni).2]; exact mem_insert_self ..
  have direct {U par} (l : Layout o U par) (u : I → ℚ) i (h : i≠o) : pair U u (par i) i=u i := by
    obtain ⟨no,e⟩ := l.2.2 i h
    have left : U (par i) \ U i=∅ := sdiff_eq_empty_iff_subset.mpr (e ▸ subset_insert ..)
    have right : U i \ U (par i)={i} := by rw [e]; ext x; simp; grind
    simp [pair,left,right]
  refine ⟨ancestor L hw,?_⟩; constructor
  · intro same; have paths : A=B := by
      funext j; ext i; rw [ancestor L hw,ancestor K hv,same,same,same]
    have parents : p=q := by
      funext i; by_cases root : i=o
      · subst i; exact L.2.1.trans K.2.1.symm
      · apply key L; obtain ⟨lp,ap⟩ := L.2.2 i root; obtain ⟨lq,aq⟩ := K.2.2 i root
        rw [←paths] at lq aq; have e := ap.symm.trans aq
        simpa only [erase_insert lp,erase_insert lq] using
          congrArg (fun s : Finset I => s.erase i) e
    refine ⟨paths,parents,?_⟩; intro i ni
    rw [←direct L w i ni,←direct K v i ni,same,parents]
  · rintro ⟨rfl,rfl,rates⟩ i j; dsimp only [pair]; congr 1 <;> apply prod_congr rfl <;> intro e m
    · exact rates e (shape L _ _ (mem_sdiff.mp m).1).1
    · exact rates e (shape L _ _ (mem_sdiff.mp m).1).1

end TreeSurvival
