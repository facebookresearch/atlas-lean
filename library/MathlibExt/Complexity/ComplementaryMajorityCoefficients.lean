/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma full_sign {n : ℕ} (x : BoolCube n) :
    cubeChi n univ x = (-1:ℝ)^(univ.filter fun i => x i=false).card := by
  have bit i : cubeVal (x i) = if x i=false then (-1:ℝ) else 1 := by cases x i <;> norm_num
  simp only [cubeChi,bit, ← prod_filter,prod_const]

/-- **Complementary Fourier coefficients of odd majority.**
On $2m+1$ independent fair signs distinguish one voter. For a set $S$ of the other $2m$
voters, let $c(S)$ be majority's correlation with the product of the distinguished sign
and the signs in $S$. Then $c(S)$ is the correlation of that latter product (over $S$
alone) with the indicator of a tie among the $2m$ voters. Replacing $S$ by its complement
among those voters multiplies $c(S)$ by $(-1)^m$. This applies to the empty and full
sets as well, including the one-voter case.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 5.19 and Corollary 5.20, pp. 122–123.
This is the coefficient symmetry with a common distinguished voter, not the asymptotic formula. -/
theorem complementary_majority_coefficients (m : ℕ) (S : Finset (Fin (2 * m))) :
    let negs := fun x : BoolCube (2 * m) => (univ.filter fun i => x i=false).card
    let maj := fun (b : Bool) x => if negs x+(if b then 0 else 1) ≤ m then (1:ℝ) else -1
    let c := fun U : Finset (Fin (2 * m)) => 𝔼 x, 𝔼 b, maj b x*cubeVal b*cubeChi (2 * m) U x
    c S = (𝔼 x, if negs x=m then cubeChi (2 * m) S x else 0) ∧ c Sᶜ=(-1:ℝ)^m*c S := by
  classical
  intro negs maj c
  have coef U : c U = 𝔼 x, if negs x=m then cubeChi (2 * m) U x else 0 := by
    apply expect_congr rfl; intro x _; rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    rcases lt_trichotomy (negs x) m with h|h|h
    · have le : negs x+1 ≤ m := by omega
      simp [maj,h.ne,h.le,le]
    · simp [maj,h]
    · simp [maj,h.ne',h.not_ge,show ¬negs x+1≤m by omega]
  refine ⟨coef S,?_⟩; rw [coef,coef,mul_expect]; apply expect_congr rfl; intro x _
  by_cases h : negs x=m
  · simp only [h,ite_true]
    have prod : cubeChi (2 * m) S x*cubeChi (2 * m) Sᶜ x = (-1:ℝ)^m := by
      calc _ = cubeChi (2 * m) univ x := prod_mul_prod_compl S _
           _ = (-1:ℝ)^(negs x) := full_sign x
           _ = _ := congrArg ((-1:ℝ)^·) h
    rcases cubeChi_eq_one_or_neg_one S x with v|v <;> simp [v] at prod ⊢ <;> linarith
  · simp [h]

end BooleanCube
