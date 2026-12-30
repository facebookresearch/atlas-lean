/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Least informative mixing proportion for two finite response rows.**
Take two distinct, strictly positive mass profiles on a finite alphabet. For a mixing
proportion in the closed unit interval, sum the squared row differences divided by
the mixed masses. For normalized rows this is Fisher information for the proportion.
There is a unique minimizer. The signs of the derivatives at zero and one, each a
weighted cubic contrast, select the left endpoint, the right endpoint, or the unique
interior zero. The excess information dominates squared distance to the minimizer
times a positive constant computed from the fourth powers of the row differences.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces a finite full-support reference law
and its product spaces. The least-informative mixture and quantitative curvature certificate are
proved here. -/
theorem mixture_information_minimum {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (ne : p ≠ q) :
    let D := fun i => q i-p i
    let m := fun t i => p i+t*D i
    let J := fun t => ∑ i,(D i)^2/m t i
    let C := fun t => ∑ i,-(D i)^3/(m t i)^2
    let B := ∑ i,(D i)^4/(max (p i) (q i))^3
    0<B ∧ ∃ t∈Icc (0:ℝ) 1,(0≤C 0 ↔ t=0) ∧ (C 1≤0 ↔ t=1) ∧
      (t∈Set.Ioo (0:ℝ) 1 → C t=0) ∧ ∀ s∈Icc (0:ℝ) 1,
        B*(s-t)^2≤J s-J t ∧ (J s=J t ↔ s=t) := by
  classical
  intro D m J C B
  obtain ⟨i,di⟩ : ∃ i,D i≠0 := by
    by_contra! all; apply ne; funext i; exact (sub_eq_zero.mp (all i)).symm
  have bounds t (ht : t∈Icc (0:ℝ) 1) j : 0<m t j ∧ m t j≤max (p j) (q j) := by
    dsimp only [m,D]; rcases le_total (p j) (q j) with h|h
    · rw [max_eq_right h]; constructor
      · linarith only [hp j,mul_nonneg ht.1 (sub_nonneg.mpr h)]
      · linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) ht.2]
    · rw [max_eq_left h]; constructor
      · nlinarith only [hq j,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
      · linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr h)]
  have mx j : 0<max (p j) (q j) := lt_max_of_lt_left (hp j)
  have bp : 0<B := sum_pos' (fun j _ => div_nonneg (by positivity) (pow_pos (mx j) _).le)
    ⟨i,mem_univ _,div_pos (by positivity) (pow_pos (lt_max_of_lt_left (hp _)) _)⟩
  have cont : ContinuousOn C (Icc (0:ℝ) 1) := by
    dsimp only [C]; apply continuousOn_finsetSum; intro j _
    apply ContinuousOn.div continuousOn_const
    · dsimp only [m]; fun_prop
    · exact fun t ht => pow_ne_zero _ (bounds t ht j).1.ne'
  have strict : StrictMonoOn C (Icc (0:ℝ) 1) := by
    intro x hx y hy lt; apply sub_pos.mp
    have e j : -(D j)^3/(m y j)^2-(-(D j)^3/(m x j)^2)=
        (y-x)*(D j)^4*(m y j+m x j)/(m x j*m y j)^2 := by
      field_simp [(bounds x hx j).1.ne',(bounds y hy j).1.ne']; dsimp only [m]; ring
    dsimp only [C]; rw [←sum_sub_distrib]; simp_rw [e]
    have nn j : 0≤(y-x)*(D j)^4*(m y j+m x j)/(m x j*m y j)^2 := by
      have h := add_pos (bounds y hy j).1 (bounds x hx j).1; positivity
    apply sum_pos' (fun j _ => nn j); refine ⟨i,mem_univ _,?_⟩
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr lt) (by positivity))
      (add_pos (bounds y hy i).1 (bounds x hx i).1))
      (sq_pos_of_pos (mul_pos (bounds x hx i).1 (bounds y hy i).1))
  have choose : ∃ t∈Icc (0:ℝ) 1,(0≤C 0 ↔ t=0) ∧ (C 1≤0 ↔ t=1) ∧ (t∈Set.Ioo (0:ℝ) 1 → C t=0) ∧
      ∀ s∈Icc (0:ℝ) 1,0≤(s-t)*C t := by
    have lt := strict (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    by_cases l : 0≤C 0
    · refine ⟨0,by simp,by simp [l],by simp [(l.trans_lt lt).not_ge],by simp,?_⟩
      intro s hs; simpa using mul_nonneg hs.1 l
    by_cases r : C 1≤0
    · refine ⟨1,by simp,by simp [l],by simp [r],by simp,?_⟩
      intro s hs; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs.2) r
    obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo zero_le_one
      cont ⟨lt_of_not_ge l,lt_of_not_ge r⟩
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,iff_of_false l ht.1.ne',iff_of_false r ht.2.ne,fun _ => eq,
      fun _ _ => by rw [eq,mul_zero]⟩
  obtain ⟨t,ht,l,r,inr,hc⟩ := choose; refine ⟨bp,t,ht,l,r,inr,?_⟩; intro s hs
  have point j : (D j)^2/m s j-(D j)^2/m t j=(s-t)*(-(D j)^3/(m t j)^2)+
      (s-t)^2*((D j)^4/((m t j)^2*m s j)) := by
    have mt := (bounds t ht j).1.ne'; have ms := (bounds s hs j).1.ne'
    field_simp [mt,ms]; dsimp only [m]; ring
  have lower j : (D j)^4/(max (p j) (q j))^3≤(D j)^4/((m t j)^2*m s j) := by
    apply div_le_div_of_nonneg_left (by positivity)
      (mul_pos (pow_pos (bounds _ ht _).1 _) (bounds _ hs _).1)
    rw [pow_succ (max (p j) (q j)) 2]
    exact mul_le_mul (pow_le_pow_left₀ (bounds _ ht _).1.le (bounds _ ht _).2 _)
      (bounds _ hs _).2 (bounds _ hs _).1.le (sq_nonneg _)
  have eq : J s-J t=(s-t)*C t+(s-t)^2*∑ j,(D j)^4/((m t j)^2*m s j) := by
    dsimp only [J,C]; rw [←sum_sub_distrib]; simp_rw [point]; rw [sum_add_distrib,←mul_sum,←mul_sum]
  have lb := sum_le_sum (s := univ) (fun j _ => lower j)
  have bound := mul_le_mul_of_nonneg_left lb (sq_nonneg (s-t))
  have le : B*(s-t)^2≤J s-J t := by rw [eq]; dsimp only [B]; linarith only [bound,hc s hs]
  refine ⟨le,⟨fun e => ?_,fun e => by rw [e]⟩⟩; by_contra diff
  have pos := mul_pos bp (sq_pos_of_ne_zero (sub_ne_zero.mpr diff)); linarith only [pos,le,e]

end MathlibExt.Probability
