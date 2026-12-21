/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **A tensor of centering kernels has an attained pointwise amplitude.**
For finite alphabets with coordinate laws $p_i$, center in every coordinate by the kernel
$1_{x_i=y_i}-p_i(y_i)$. Among scores bounded by one the largest absolute output at $x$
is $\prod_i 2(1-p_i(x_i))$, hence at most $2^n$. Zero atom masses are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.19, p. 237, asks for the general sup-norm bound with factor
two per active coordinate. The exact row norm for full centering under unequal finite coordinate
laws, its attaining score and its reduction to the book’s bound are proved here. -/
theorem exact_product_interaction_amplitude {I Ω : Type*} [Fintype I] [DecidableEq I]
    [Fintype Ω] [DecidableEq Ω]
    (p : I → Ω → ℝ) (nn : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1) (x : I → Ω) :
    let K := fun (y : I → Ω) => ∏ i, ((if x i=y i then (1:ℝ) else 0)-p i (y i))
    let M := ∏ i, (2*(1-p i (x i)))
    IsGreatest {v : ℝ | ∃ f : (I → Ω) → ℝ, (∀ y, |f y| ≤ 1) ∧ v=|∑ y,K y*f y|} M ∧
      M ≤ (2:ℝ)^Fintype.card I := by
  classical
  intro K M
  have ub i : p i (x i) ≤ 1 := one i ▸ single_le_sum (fun j _ => nn i j) (mem_univ _)
  have row i : (∑ a, |(if x i=a then (1:ℝ) else 0)-p i a|)=2*(1-p i (x i)) := by
    rw [←sum_erase_add _ _ (mem_univ (x i))]
    simp only [ite_true,abs_of_nonneg (sub_nonneg.mpr (ub i))]
    have e a (h : a ∈ univ.erase (x i)) : |(if x i=a then (1:ℝ) else 0)-p i a|=p i a := by
      rw [ite_eq_right (ne_of_mem_erase h).symm,zero_sub,abs_neg,abs_of_nonneg (nn i a)]
    rw [sum_congr rfl e]; have t := sum_erase_add (s := univ) (p i) (mem_univ (x i)); rw [one] at t
    linarith
  have mass : (∑ y, |K y|)=M := by
    dsimp only [K,M]; simp_rw [abs_prod]
    rw [←Fintype.prod_sum (fun i a => |(if x i=a then (1:ℝ) else 0)-p i a|)]; simp_rw [row]
  refine ⟨⟨?_,?_⟩,?_⟩
  · let f := fun y => if K y < 0 then (-1:ℝ) else 1
    refine ⟨f,fun y => by dsimp [f]; split_ifs <;> norm_num,?_⟩
    have e y : K y*f y=|K y| := by
      dsimp [f]; split_ifs with h <;> simp_all [abs_of_neg,abs_of_nonneg]
    simp_rw [e]; rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),mass]
  · rintro v ⟨f,h,rfl⟩
    calc _ ≤ ∑ y, |K y*f y| := abs_sum_le_sum_abs ..
         _ ≤ ∑ y, |K y| := by
           apply sum_le_sum; intro y _; rw [abs_mul]
           simpa using mul_le_mul_of_nonneg_left (h y) (abs_nonneg (K y))
         _ = _ := mass
  · calc M ≤ ∏ _ : I, (2:ℝ) := prod_le_prod₀ (fun i _ => by linarith [ub i])
             (fun i _ => by linarith [nn i (x i)])
         _ = _ := by simp

end MathlibExt.Probability
