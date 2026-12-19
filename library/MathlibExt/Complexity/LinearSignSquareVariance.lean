/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

private lemma splitAvg {n : ℕ} (f : BoolCube (n + 1) → ℝ) :
    (𝔼 x, f x) = 𝔼 y : BoolCube n, (f (Fin.cons true y)+f (Fin.cons false y))/2 := by
  simp only [expect_eq_sum_div_two_pow]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,pow_succ,← sum_div,sum_add_distrib]; ring

private lemma moments (n : ℕ) (a : Fin n → ℝ) :
    let L := fun x : BoolCube n => ∑ i, a i*cubeVal (x i)
    let V := ∑ i, a i^2
    (𝔼 x, L x^2)=V ∧ (𝔼 x, L x^4)=3*V^2-2*∑ i, a i^4 := by
  intro L V; induction n with
  | zero => simp [L,V]
  | succ n ih =>
    let b i := a (Fin.succ i); let H (y : BoolCube n) := ∑ i,b i*cubeVal (y i)
    have h := ih b; change (𝔼 y,H y^2)=_ ∧ (𝔼 y,H y^4)=_ at h
    have val t (y : BoolCube n) : L (Fin.cons t y)=a 0*cubeVal t+H y := by
      dsimp only [L,H,b]; rw [Fin.sum_univ_succ]; simp
    have v : V=a 0^2+∑ i,b i^2 := Fin.sum_univ_succ _
    rw [v,splitAvg,splitAvg (fun x => L x^4),Fin.sum_univ_succ (fun i => a i^4)]
    simp_rw [val,cubeVal_true,cubeVal_false,mul_one,mul_neg_one]
    have s2 y : ((a 0+H y)^2+(-a 0+H y)^2)/2=a 0^2+H y^2 := by ring
    have s4 y : ((a 0+H y)^4+(-a 0+H y)^4)/2=a 0^4+(6*a 0^2)*(H y^2)+H y^4 := by ring
    simp_rw [s2,s4,expect_add_distrib,← mul_expect,Fintype.expect_const,h.1,h.2]
    exact ⟨trivial,by dsimp only [b]; ring⟩

/-- **Squaring a weighted sum of fair signs gives a sharp variance formula.**
For $L=\sum_i a_i x_i$ let $V=\sum_i a_i^2$. The fourth moment is
$3V^2-2\sum_i a_i^4$, so the variance of $L^2$ is $2(V^2-\sum_i a_i^4)$.
In positive dimension $n$ this is at most $2(1-1/n)V^2$, with equality precisely when
each $a_i^2$ equals $V/n$. Zero weights and the identically zero score are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, which asks for the variance of the square of a
homogeneous first-level score. The fourth-moment identity, the sharp variance bound at fixed
coefficient energy and dimension, and its equality criterion are proved here. -/
theorem linear_sign_square_variance {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    let L := fun x : BoolCube n => ∑ i, a i*cubeVal (x i)
    let V := ∑ i, a i^2
    let W := boolVariance (fun x => L x^2)
    (𝔼 x, L x^4) = 3*V^2-2*∑ i,a i^4 ∧ W = 2*(V^2-∑ i,a i^4) ∧
      W ≤ 2*(1-1/(n:ℝ))*V^2 ∧ (W = 2*(1-1/(n:ℝ))*V^2 ↔ ∀ i, a i^2 = V/n) := by
  intro L V W; have h := moments n a
  change (𝔼 x,L x^2)=V ∧ (𝔼 x,L x^4)=_ at h
  have val : W = 2*(V^2-∑ i,a i^4) := by
    dsimp only [W]; rw [boolVariance_eq_expect_sq_sub_sq]; simp_rw [← pow_mul]; norm_num
    rw [h.1,h.2]; ring
  have pos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have gap : 2*(1-1/(n:ℝ))*V^2 - W = 2*∑ i,(a i^2-V/n)^2 := by
    rw [val]; have e i : (a i^2-V/n)^2=a i^4-(2*V/n)*a i^2+(V/n)^2 := by ring
    simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    change _=2*((∑ i,a i^4)-(2*V/n)*V+n*(V/n)^2); field_simp; ring
  have nn : 0≤∑ i,(a i^2-V/n)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨h.2,val,by linarith,?_⟩; constructor
  · intro e i; have z : (∑ i,(a i^2-V/n)^2)=0 := by linarith only [gap,e]
    have zi := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i^2-V/n)).mp z i (mem_univ _)
    nlinarith only [zi]
  · intro e
    simp only [e,sub_self,zero_pow (by decide : 2≠0),sum_const_zero,mul_zero] at gap; linarith

end BooleanCube
