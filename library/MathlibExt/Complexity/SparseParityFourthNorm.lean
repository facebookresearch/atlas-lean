/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real Finset
open scoped BigOperators

/-- **A sparse parity spectrum bounds a test's fourth norm.**
Let $f$ be a real score on independent fair bits and let $s$ be the count of its nonzero
Walsh coefficients. Its fourth moment is at most $s$ times the square of its second
moment. Equivalently its probability $L^4$ norm is at most $s^{1/4}\|f\|_2$, including
when the support is empty.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.34, p. 276, which asks for the fourth-norm estimate from
Fourier sparsity. The fourth-power formulation and its zero-score endpoint are proved here. -/
theorem sparse_parity_fourth_norm {n : ℕ} (f : BoolCube n → ℝ) :
    let s := (univ.filter fun S : Finset (Fin n) => boolFourierCoeff n f S ≠ 0).card
    let V := 𝔼 x, f x ^ 2
    let M := 𝔼 x, f x ^ 4
    M ≤ s * V^2 ∧ M^(1/4 : ℝ) ≤ (s : ℝ)^(1/4 : ℝ)*sqrt V := by
  classical
  intro s V M; let u := boolFourierCoeff n f
  let F := univ.filter fun S => u S≠0
  have V0 : 0≤V := expect_nonneg fun _ _ => sq_nonneg _
  have Vsum : (∑ S ∈ F,(u S)^2)=V := by
    rw [show V=∑ S,(u S)^2 from expect_sq_eq_sum_boolFourierCoeff_sq f]
    apply sum_subset (filter_subset ..); intro i _ hi
    have z : u i=0 := by simpa [F] using hi
    simp [z]
  have bound x : f x^2 ≤ s*V := by
    have inv : f x=∑ S ∈ F,u S*cubeChi n S x := by
      rw [← sum_boolFourierCoeff_mul_cubeChi f x]; dsimp only [F,u]; rw [sum_filter]
      apply sum_congr rfl
      intro S _; split_ifs with h; · rfl
      simp_all
    have cs := sq_sum_le_card_mul_sum_sq (s := F) (f := fun S => u S*cubeChi n S x)
    have ch S : cubeChi n S x^2=1 := by simp [sq]
    rw [inv]; simp only [mul_pow,ch,mul_one,Vsum] at cs; exact cs
  have H : M≤s*V^2 := by
    have h := expect_le_expect (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_right (bound x) (sq_nonneg (f x))
    simp only [← pow_add, ← Finset.mul_expect] at h; simpa [M,V,pow_succ,mul_assoc] using h
  refine ⟨H,?_⟩
  apply (rpow_le_rpow (expect_nonneg fun _ _ => by positivity) H (by norm_num : (0:ℝ)≤1/4)).trans_eq
  rw [mul_rpow (by positivity) (sq_nonneg V), ← rpow_natCast_mul V0,
    show ((2:ℕ):ℝ)*(1/4)=1/2 by norm_num,sqrt_eq_rpow]

end BooleanCube
