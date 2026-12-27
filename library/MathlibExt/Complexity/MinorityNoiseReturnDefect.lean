/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Set

/-- **Minority self-returns sharpen the bound on cube noise disagreement.**
Let $A$ be any vertex set of mass $a$ (for instance the minority label class) and flip each
coordinate with probability $d\in[0,1]$. The disagreement probability equals $2a$ minus twice the
joint mass of two visits to $A$, hence is at most $2a[1-(1-d)^n]$, and at most $2a$. At $0<d<1$ the
first bound is an equality precisely when $A$ contains at most one vertex.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.39, p. 64, asks for the bound twice the minority mass on
noise sensitivity at every flip probability. The joint-return identity, self-loop correction and
equality criterion in terms of distinct minority inputs are proved here. -/
theorem minority_noise_return_defect {n : ℕ} (A : Finset (BoolCube n)) (d : ℝ)
    (hd : d ∈ Icc (0 : ℝ) 1) :
    let N := (2:ℝ)^n
    let a := (A.card:ℝ)/N
    let K := fun x y : BoolCube n => ∏ i,if x i=y i then 1-d else d
    let D := (∑ x,∑ y,if (x∈A ↔ y∈A) then 0 else K x y)/N
    let J := (∑ x∈A,∑ y∈A,K x y)/N
    D=2*a-2*J ∧ D ≤ 2*a*(1-(1-d)^n) ∧ D ≤ 2*a ∧
      (0 < d → d < 1 → (D=2*a*(1-(1-d)^n) ↔ (A:Set (BoolCube n)).Subsingleton)) := by
  classical
  intro N a K D J
  have np : 0<N := by dsimp [N]; positivity
  have nn x y : 0 ≤ K x y := prod_nonneg fun i _ => by
    split_ifs <;> first | exact sub_nonneg.mpr hd.2 | exact hd.1
  have sym x y : K x y=K y x := by dsimp [K]; simp_rw [eq_comm]
  have row x : (∑ y,K x y)=1 := by
    dsimp only [K]; rw [←Fintype.prod_sum (fun i (b : Bool) => if x i=b then 1-d else d)]
    have e i : (∑ b : Bool,if x i=b then 1-d else d)=1 := by
      cases x i <;> rw [Fintype.sum_bool] <;> simp
    simp_rw [e,prod_const_one]
  have col y : (∑ x,K x y)=1 := by simp_rw [sym _ y]; exact row y
  let ret := ∑ x∈A,∑ y∈A.erase x,K x y
  have dec : (∑ x∈A,∑ y∈A,K x y)=(A.card:ℝ)*(1-d)^n+ret := by
    rw [show (A.card:ℝ)*(1-d)^n=∑ _∈A,(1-d)^n by simp,←sum_add_distrib]
    apply sum_congr rfl; intro x hx
    have diag : K x x=(1-d)^n := by simp [K]
    rw [←sum_erase_add _ _ hx,diag]; ring
  have eq : D=2*a-2*J := by
    have each x y : (if (x∈A ↔ y∈A) then 0 else K x y)=
        (if x∈A then K x y else 0)+(if y∈A then K x y else 0)-
          2*(if x∈A ∧ y∈A then K x y else 0) := by
      by_cases hx : x∈A <;> by_cases hy : y∈A <;> simp [hx,hy]; ring
    have both x : (∑ y,if x∈A ∧ y∈A then K x y else 0)=if x∈A then ∑ y∈A,K x y else 0 := by
      by_cases hx : x∈A <;> simp [hx,sum_ite_mem]
    have first x : (∑ y,if x∈A then K x y else 0)=if x∈A then (1:ℝ) else 0 := by
      by_cases h : x∈A <;> simp [h,row]
    have second : (∑ x,∑ y,if y∈A then K x y else 0)=(A.card:ℝ) := by
      rw [sum_comm]; have e y : (∑ x,if y∈A then K x y else 0)=if y∈A then (1:ℝ) else 0 := by
        by_cases h : y∈A <;> simp [h,col]
      simp_rw [e]; simp [sum_ite_mem]
    dsimp only [D,a,J]; simp_rw [each,sum_sub_distrib,sum_add_distrib,←mul_sum,both,first]
    rw [second]; simp [sum_ite_mem]; ring
  have rnn : 0 ≤ ret := sum_nonneg fun x _ => sum_nonneg fun y _ => nn x y
  have exactR : D=2*a*(1-(1-d)^n)-2*ret/N := by rw [eq]; dsimp only [J,a]; rw [dec]; ring
  have correction := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) rnn) np.le
  refine ⟨eq,by linarith only [exactR,correction],?_,?_⟩
  · have jnn : 0 ≤ J := div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => nn x y) np.le
    linarith only [eq,jnn]
  · intro pos lt
    have strict x y : 0 < K x y := prod_pos fun i _ => by
      split_ifs <;> first | exact sub_pos.mpr lt | exact pos
    have z : D=2*a*(1-(1-d)^n) ↔ ret=0 := by rw [exactR,sub_eq_self,div_eq_zero_iff]; simp [np.ne']
    rw [z]; dsimp only [ret]; rw [sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => nn x y]
    constructor
    · intro van x hx y hy; by_contra ne
      have h := (sum_eq_zero_iff_of_nonneg fun y _ => nn x y).mp (van x hx) y
        (mem_erase.mpr ⟨Ne.symm ne,hy⟩)
      exact (strict x y).ne' h
    · intro sub x hx; apply sum_eq_zero; intro y hy
      exact False.elim ((ne_of_mem_erase hy) (sub (mem_of_mem_erase hy) hx))

end BooleanCube
