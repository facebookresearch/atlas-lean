/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma orth {n} (x y : BoolCube n) :
    (𝔼 F : BoolCube n → Bool, cubeVal (F x) * cubeVal (F y)) = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y; simp [cubeVal_mul_self]
  · let flip (F : BoolCube n → Bool) := Function.update F x (!F x)
    have inv : Function.Involutive flip := by
      intro F; funext z; by_cases e : z = x <;> simp [flip,e]
    have eq := Fintype.expect_bijective flip inv.bijective
      (fun F => cubeVal (F x) * cubeVal (F y)) (fun F => -(cubeVal (F x) * cubeVal (F y)))
      (fun F => by simp [flip,Function.update_of_ne (Ne.symm h),cubeVal_not])
    rw [expect_neg_distrib] at eq; simp [h]; linarith

private lemma second {n} (S : Finset (Fin n)) :
    (𝔼 F : BoolCube n → Bool, boolFourierCoeff n (fun x => cubeVal (F x)) S ^ 2) = 1 / 2^n := by
  let N : ℝ := 2^n
  have nz : N ≠ 0 := by dsimp [N]; positivity
  have exp (F : BoolCube n → Bool) : boolFourierCoeff n (fun x => cubeVal (F x)) S ^ 2 =
      (∑ x, ∑ y, (cubeChi n S x * cubeChi n S y) * (cubeVal (F x) * cubeVal (F y))) / N^2 := by
    rw [boolFourierCoeff_eq_sum_div_two_pow,div_pow,sq (∑ x, _),sum_mul]; simp_rw [mul_sum]
    congr 1; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring
  simp_rw [exp, ← expect_div,expect_sum_comm, ← mul_expect,orth]
  simp [mul_ite, BoolCube,N, sq, div_eq_mul_inv]

/-- **Typical stable influence of a uniformly random Boolean function.** Sample every entry
of the truth table of a Boolean function of $n$ bits by an independent fair coin and fix a
coordinate. At stability parameter $1-\delta$, the mean stable influence of that coordinate is
$(1-\delta/2)^n/(2-\delta)$, including both endpoints $0\le\delta\le1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.1, Fact 6.8, p. 145. -/
theorem mean_stable_influence {n : ℕ} (i : Fin n) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 F : BoolCube n → Bool, ∑ S : Finset (Fin n) with i ∈ S,
      (1-δ)^(S.card-1) * boolFourierCoeff n (fun x => cubeVal (F x)) S ^ 2) =
      (1-δ/2)^n / (2-δ) := by
  classical
  let J := (univ : Finset (Fin n)).erase i
  have e : (∑ S : Finset (Fin n) with i ∈ S, (1-δ)^(S.card-1)) = (2-δ)^(n-1) := by
    calc _ = ∑ T ∈ J.powerset, (1-δ)^T.card := by
           apply sum_nbij' (fun S => S.erase i) (fun T => insert i T)
           · intro S _; simp [J,subset_erase]
           · intro T hT; simp
           · intro S hS; exact insert_erase (mem_filter.mp hS).2
           · intro T hT; apply erase_insert
             exact fun hi => (mem_erase.mp ((mem_powerset.mp hT) hi)).1 rfl
           · intro S hS; rw [card_erase_of_mem (mem_filter.mp hS).2]
         _ = ∏ _j ∈ J, (1+(1-δ)) := by
           simpa using (prod_one_add (f := fun _ : Fin n => 1-δ) J).symm
         _ = _ := by simp [J,show 1+(1-δ)=2-δ by ring]
  simp_rw [expect_sum_comm, ← mul_expect,second]; rw [← sum_mul,e]
  have big : 0 < 2-δ := by linarith [hδ.2]
  obtain ⟨m,em⟩ : ∃ m, n = m+1 := ⟨n-1,by have := i.isLt; omega⟩
  rw [em, Nat.add_sub_cancel,show 1-δ/2=(2-δ)/2 by ring,div_pow,pow_succ]
  field_simp; ring

end BooleanCube
