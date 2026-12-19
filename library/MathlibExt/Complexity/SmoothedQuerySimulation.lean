/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Perturbing query addresses implements a smoothed oracle exactly.**
Fix $m$ addresses on the $n$-bit cube and a Boolean predicate on their answers. A score in
$[-1,1]$ specifies a sign answer by its mean; answers are drawn independently, even for
repeated addresses. Before each query, perturb its bits independently with correlation
$r\in[0,1]$. Acceptance is exactly that obtained by using the noise-smoothed means at the
original addresses. For a dictator the difference from unperturbed acceptance is at most
$m(1-r)/2$, for every choice of the predicate and addresses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 7.24(a–b), p. 200, which asks how to implement a smoothed
oracle in a bounded-arity dictatorship test and bound the loss in dictator acceptance. The exact
fixed-query kernel identity and the arity-dependent completeness bound are proved here; no
hardness reduction is asserted. -/
theorem smoothed_query_simulation {n m : ℕ} (x : Fin m → BoolCube n) (P : BoolCube m → Bool)
    (r : Set.Icc (0 : ℝ) 1) :
    let K := fun (u v : BoolCube n) => ∏ i, (1+(r:ℝ)*cubeVal (u i)*cubeVal (v i))/2
    let p := fun (z : ℝ) (b : Bool) => (1+cubeVal b*z)/2
    let A := fun (h : BoolCube n → ℝ) (y : Fin m → BoolCube n) =>
      ∑ b : BoolCube m, (∏ i, p (h (y i)) (b i)) * (if P b then 1 else 0)
    (∀ h : BoolCube n → Set.Icc (-1 : ℝ) 1,
      (∑ y : Fin m → BoolCube n, (∏ i, K (x i) (y i))*A (fun z => (h z:ℝ)) y) =
        A (boolNoiseOp r (fun z => (h z:ℝ))) x) ∧
      ∀ j : Fin n, |A (boolNoiseOp r (fun z => cubeVal (z j))) x -
        (if P (fun i => x i j) then 1 else 0)| ≤ m*(1-(r:ℝ))/2 := by
  classical
  intro K p A
  have mass u : (∑ v,K u v)=1 := by
    simpa [boolNoiseOp,K] using congrFun (boolNoiseOp_const (n := n) r 1) u
  have draw (h : BoolCube n → ℝ) u b : (∑ v,K u v*p (h v) b)=p (boolNoiseOp r h u) b := by
    dsimp only [p]; simp_rw [mul_div_assoc',mul_add,mul_one,mul_left_comm (K _ _) (cubeVal _)]
    rw [← sum_div,sum_add_distrib, ← mul_sum,mass]; rfl
  constructor
  · intro h; let f := fun z => (h z:ℝ)
    dsimp only [A]; simp_rw [mul_sum, ← mul_assoc, ← prod_mul_distrib]; rw [sum_comm]
    apply sum_congr rfl; intro b _
    rw [← sum_mul, ← Fintype.prod_sum (fun i y => K (x i) y*p (f y) (b i))]
    simp_rw [draw]; rfl
  · intro j
    have sm y : boolNoiseOp r (fun z => cubeVal (z j)) y=r*cubeVal (y j) := by
      rw [show (fun z : BoolCube n => cubeVal (z j))=cubeChi n {j} by funext; simp]
      simpa only [cubeChi_singleton,card_singleton,pow_one] using
        congrFun (boolNoiseOp_cubeChi (n := n) r {j}) y
    let b₀ : BoolCube m := fun i => x i j
    let w (b : BoolCube m) := ∏ i,p (r*cubeVal (x i j)) (b i)
    have non b : 0≤w b := by
      apply prod_nonneg; intro i _; dsimp only [p]
      cases b i <;> cases x i j <;> simp <;> linarith [r.property.2,r.property.1]
    have total : (∑ b,w b)=1 := by
      dsimp only [w]; rw [← Fintype.prod_sum (fun i b => p (r*cubeVal (x i j)) b)]
      have norm z : (∑ b : Bool,p z b)=1 := by simp [p]; ring
      simp_rw [norm]; simp
    have hit : w b₀=((1+(r:ℝ))/2)^m := by
      dsimp only [w,b₀,p]; simp_rw [mul_left_comm (cubeVal _) (r:ℝ),cubeVal_mul_self,mul_one]
      simp [div_pow]
    have err : 1-w b₀≤m*(1-(r:ℝ))/2 := by
      rw [hit]; have e := one_add_mul_le_pow (show -2≤((r:ℝ)-1)/2 by linarith [r.property.1]) m
      rw [show 1+((r:ℝ)-1)/2=(1+r)/2 by ring] at e; linarith
    let ind := fun b : BoolCube m => if P b then (1:ℝ) else 0
    have z : A (boolNoiseOp r (fun z => cubeVal (z j))) x=(∑ b,w b*ind b) := by
      dsimp only [A,w,ind]; simp_rw [sm]
    rw [z]; change |(∑ b,w b*ind b)-ind b₀|≤_
    have id : ind b₀=(∑ b,w b*ind b₀) := by rw [← sum_mul,total,one_mul]
    conv_lhs => arg 1; rhs; rw [id]
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans; apply le_trans _ err
    have rem : 1-w b₀=(univ.erase b₀).sum w := by
      have h := sum_erase_add _ w (mem_univ b₀); linarith only [h,total]
    rw [rem]
    rw [← sum_erase_add _ _ (mem_univ b₀)]; simp only [sub_self,abs_zero,add_zero]
    apply sum_le_sum; intro b _; dsimp only [ind]
    cases P b <;> cases P b₀ <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_zero,
      mul_one,sub_zero,zero_sub,abs_neg,abs_of_nonneg (non b),sub_self,abs_zero] <;>
      first | exact non b | exact le_rfl

end BooleanCube
