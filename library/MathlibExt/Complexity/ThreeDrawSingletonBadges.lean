/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem singletonSplit (x y : ℝ) (ne : x ≠ y)
    (hit : x * (1 - x) ^ 2 = y * (1 - y) ^ 2) : (1-x-y)^2=x*y ∧ 2/3<x+y := by
  have prod : (x-y)*((1-x-y)^2-x*y)=0 := by linear_combination hit
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne))
  refine ⟨eq,?_⟩; by_contra! small
  have a : 0≤2-3*(x+y) := by linarith only [small]
  have b : 0≤2-(x+y) := by linarith only [small]
  nlinarith only [eq,mul_nonneg a b,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

/-- **Three-draw singleton badges can hide only a transposition of two named masses.**
Draw three iid labels from a strictly positive normalized law on a finite alphabet. Record
for each label the fraction of panels in which it occurs exactly once, including panels
that issue no badges. Two laws give identical named frequencies exactly when they coincide
or exchange two unequal masses whose product equals the square of the total mass outside
those two labels. All other named masses must remain unchanged. The statement does not
require a unique exchangeable pair: different transpositions of the same law can each fit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the independent finite product law. The
named singleton ambiguity criterion is derived here. -/
theorem three_draw_singleton_badges {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (total : ∑ i, p i = 1) (totQ : ∑ i, q i = 1) :
    (∀ i,3*p i*(1-p i)^2=3*q i*(1-q i)^2) ↔ p=q ∨
      ∃ i j,i≠j ∧ p i≠p j ∧ (1-p i-p j)^2=p i*p j ∧ q i=p j ∧ q j=p i ∧
        ∀ k,k≠i → k≠j → p k=q k := by
  classical
  constructor
  · intro obs; by_cases eq : p=q
    · exact Or.inl eq
    right; obtain ⟨i,hi⟩ : ∃ i,p i≠q i := by
      by_contra! all; exact eq (funext all)
    let S := fun j => p j+q j
    have mass : ∑ j,S j=2 := by dsimp [S]; rw [sum_add_distrib,total,totQ]; norm_num
    have cap (s : Finset I) : ∑ k∈s,S k≤2 := by
      rw [←mass]; exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun k _ _ => (add_pos (hp k) (hq k)).le)
    have split j (ne : p j≠q j) : (1-p j-q j)^2=p j*q j ∧ 2/3<S j := by
      apply singletonSplit _ _ ne; linear_combination (obs j)/3
    by_cases nd : ∃ j,j≠i ∧ p j≠q j
    · obtain ⟨j,ji,hj⟩ := nd
      have outside k (ki : k≠i) (kj : k≠j) : p k=q k := by
        by_contra n; have z := cap {i,j,k}; simp [Ne.symm ji,Ne.symm ki,Ne.symm kj] at z
        linarith only [z,(split i hi).2,(split j hj).2,(split k n).2]
      have align : p i+p j=q i+q j := by
        let set : Finset I := {i,j}; have ss : ∑ k∈univ \ set,p k=∑ k∈univ \ set,q k := by
          apply sum_congr rfl; intro k hk; have l := (mem_sdiff.mp hk).2
          simp only [set,mem_insert,mem_singleton,not_or] at l; exact outside k l.1 l.2
        have a := sum_sdiff (s₁:=set) (s₂:=univ) (f:=p) (subset_univ _)
        have b := sum_sdiff (s₁:=set) (s₂:=univ) (f:=q) (subset_univ _)
        rw [ss,total] at a; rw [totQ] at b
        have z := add_left_cancel (a.trans b.symm); simpa [set,Ne.symm ji] using z
      have lim : (p i+q i)+(p j+q j)≤2 := by simpa [Ne.symm ji,S] using cap {i,j}
      have a := (split i hi).1; have b := (split j hj).1
      have root : (p i+q i-p j-q j)*(3*(p i+q i+p j+q j)-8)=0 := by
        linear_combination 4*a-4*b-(p i-q i-p j+q j)*align
      have n : 3*(p i+q i+p j+q j)-8≠0 := by linarith only [lim]
      have equal := (mul_eq_zero.mp root).resolve_right n
      have ij : q i=p j := by linarith only [align,equal]
      have jI : q j=p i := by linarith only [align,equal]
      exact ⟨i,j,Ne.symm ji,ij ▸ hi,ij ▸ a,ij,jI,outside⟩
    · exfalso; push Not at nd
      have z : ∑ k∈univ.erase i,p k=∑ k∈univ.erase i,q k := sum_congr rfl fun k hk =>
        nd k (ne_of_mem_erase hk)
      have a := sum_erase_add (s:=univ) p (mem_univ i)
      have b := sum_erase_add (s:=univ) q (mem_univ i)
      rw [z,total] at a; rw [totQ] at b; exact hi (add_left_cancel (a.trans b.symm))
  · rintro (rfl|⟨i,j,_,_,z,ij,ji,other⟩) k
    · rfl
    · by_cases ki : k=i
      · rw [ki,ij]; linear_combination 3*(p i-p j)*z
      by_cases kj : k=j
      · rw [kj,ji]; linear_combination 3*(p j-p i)*z
      rw [other k ki kj]

end MathlibExt.Probability
