/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Gaussian smoothing strictly orders likelihood ratios unless the prior ratios are constant.**
Take a nonempty finite list of strictly increasing centers, positive baseline weights and
positive nondecreasing weight ratios. The two mixtures use the same variance $v>0$. Their
likelihood ratio is nondecreasing in the observation. It rises strictly between any two
ordered observations exactly when some pair of prior weight ratios rises strictly. The cross
difference of mixture values is given by a sum of two-center determinants.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density. The
two-observation determinant for finite mixtures with ordered distinct centers and common
positive variance, and the strict monotonicity criterion for their likelihood ratio, are proved
here. -/
theorem gaussian_mixture_ratio_order {n : ℕ} [NeZero n] (u q r : Fin n → ℝ)
    (centers : StrictMono u) (weights : ∀ i, 0 < q i) (ratios : ∀ i, 0 < r i)
    (order : Monotone r) (v : ℝ) (hv : 0 < v) :
    let K := fun x i => exp (-(x-u i)^2/(2*v))
    let F := fun x => ∑ i,q i*r i*K x i
    let G := fun x => ∑ i,q i*K x i
    let L := fun x => F x/G x
    (∀ x,0<L x) ∧ Monotone L ∧ ∀ x y,x<y →
      2*(F y*G x-F x*G y)=(∑ i,∑ j,q i*q j*(r j-r i)*(K x i*K y j-K y i*K x j)) ∧
      (L x<L y ↔ ∃ i j,i<j ∧ r i<r j) := by
  classical
  intro K F G L
  have gp x : 0<G x := sum_pos (fun i _ => mul_pos (weights i) (exp_pos _)) univ_nonempty
  have fp x : 0<F x :=
    sum_pos (fun i _ => mul_pos (mul_pos (weights i) (ratios i)) (exp_pos _)) univ_nonempty
  let h := fun x y i j => q i*q j*(r j-r i)*(K x i*K y j-K y i*K x j)
  have total x y : 2*(F y*G x-F x*G y)=(∑ i,∑ j,h x y i j) := by
    let t := fun x y i j => q i*r i*K x i*(q j*K y j)
    have sums x y : (∑ i,∑ j,t x y i j)=F x*G y := by
      dsimp only [F,G,t]; rw [sum_mul]; simp_rw [mul_sum]
    have term i j : h x y i j=t y x j i-t x y j i+t y x i j-t x y i j := by dsimp [h,t]; ring
    simp only [term,sum_sub_distrib,sum_add_distrib]
    rw [sum_comm (f := fun i j => t y x j i),sum_comm (f := fun i j => t x y j i),
      sums,sums]; ring
  have cross x y (xy : x<y) i j (ij : i<j) : 0<K x i*K y j-K y i*K x j := by
    apply sub_pos.mpr; dsimp only [K]; rw [←exp_add,←exp_add,exp_lt_exp]
    rw [←add_div,←add_div,div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr xy) (sub_pos.mpr (centers ij))]
  have sym x y i j : h x y i j=h x y j i := by dsimp [h]; ring
  have sign x y (xy : x<y) i j : 0≤h x y i j := by
    have le k l (kl : k<l) : 0≤h x y k l :=
      mul_nonneg (mul_nonneg (mul_pos (weights _) (weights _)).le
        (sub_nonneg.mpr (order kl.le))) (cross x y xy k l kl).le
    rcases lt_trichotomy i j with e|e|e
    · exact le _ _ e
    · simp [h,e]
    · rw [sym]; exact le _ _ e
  have inc x y (xy : x<y) : L x≤L y := by
    apply (div_le_div_iff₀ (gp x) (gp y)).mpr
    linarith only [total x y,sum_nonneg (s := univ) (fun i _ =>
      sum_nonneg (s := univ) fun j _ => sign x y xy i j)]
  refine ⟨fun x => div_pos (fp x) (gp x),
    fun x y xy => xy.eq_or_lt.elim (fun e => e ▸ le_rfl) (inc x y),?_⟩
  intro x y xy; refine ⟨total x y,⟨?_,?_⟩⟩
  · intro up; by_contra! fail
    have flat i j : r i=r j := by rcases le_total i j with le|le <;> rcases le.eq_or_lt with e|e
                                  · rw [e]
                                  · exact le_antisymm (order e.le) (fail _ _ e)
                                  · rw [e]
                                  · exact (le_antisymm (order e.le) (fail _ _ e)).symm
    have z i j : h x y i j=0 := by dsimp only [h]; rw [flat j i,sub_self,mul_zero,zero_mul]
    have t := total x y; simp only [z,sum_const_zero] at t
    have := (div_lt_div_iff₀ (gp x) (gp y)).mp up; linarith
  · rintro ⟨i,j,ij,gt⟩
    have pos : 0<h x y i j :=
      mul_pos (mul_pos (mul_pos (weights _) (weights _)) (sub_pos.mpr gt)) (cross x y xy i j ij)
    have e := (single_le_sum (fun k _ => sign x y xy i k) (mem_univ j)).trans
      (single_le_sum (fun k _ => sum_nonneg fun l _ => sign x y xy k l) (mem_univ i))
    apply (div_lt_div_iff₀ (gp x) (gp y)).mpr; linarith only [pos,e,total x y]

end MathlibExt.Probability
