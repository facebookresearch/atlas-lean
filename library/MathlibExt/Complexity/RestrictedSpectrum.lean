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

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Fourier complexity after fixing input bits.** Keep the coordinates in $J$ free and fill
the remaining positions from a fixed string. Each surviving coefficient is a signed sum of
the original coefficients whose frequencies intersect $J$ in its index. Neither the spectral
one-norm nor the number of nonzero coefficients can increase under this operation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 3.21, p. 76, gives the restriction formula for Fourier
coefficients. Exercise 3.7, p. 86, asks for monotonicity of Fourier sparsity and spectral
one-norm under restriction. Those two inequalities are proved here. -/
theorem restriction_spectral_complexity {n : ℕ} (f : BoolCube n → ℝ) (J : Finset (Fin n))
    (z : BoolCube n) :
    let g := fun x : BoolCube n => f (fun i => if i ∈ J then x i else z i)
    let a := boolFourierCoeff n f
    let b := boolFourierCoeff n g
    (∀ S, b S = ∑ T : Finset (Fin n) with T ∩ J = S, a T * cubeChi n (T \ J) z) ∧
      (∑ S, |b S|) ≤ ∑ T, |a T| ∧ (univ.filter (fun S => b S ≠ 0)).card ≤
        (univ.filter (fun T => a T ≠ 0)).card := by
  classical
  intro g a b
  let c S := ∑ T : Finset (Fin n) with T ∩ J = S, a T * cubeChi n (T \ J) z
  have split (T : Finset (Fin n)) (x) : cubeChi n T (fun i => if i ∈ J then x i else z i) =
      cubeChi n (T \ J) z * cubeChi n (T ∩ J) x := by
    rw [cubeChi,cubeChi,cubeChi, ← prod_sdiff (f := fun i => cubeVal (if i ∈ J then x i else z i))
      (show T ∩ J ⊆ T from inter_subset_left)]
    rw [show T \ (T ∩ J) = T \ J by ext; simp]
    congr 1
    · apply prod_congr rfl; intro i hi; simp [(mem_sdiff.mp hi).2]
    · apply prod_congr rfl; intro i hi; simp [(mem_inter.mp hi).2]
  have rep (x) : (∑ S, c S * cubeChi n S x) = g x := by
    rw [show g x = _ from (sum_boolFourierCoeff_mul_cubeChi f _).symm]
    simp only [c,sum_mul]; rw [← sum_fiberwise_of_maps_to (g := fun T => T ∩ J)
      (t := univ) (fun T _ => mem_univ _) (fun T => boolFourierCoeff n f T *
        cubeChi n T (fun i => if i ∈ J then x i else z i))]
    apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T hT
    rw [split, (mem_filter.mp hT).2]; dsimp [a]; ring
  have coeff (S) : b S = c S := by
    change boolFourierCoeff n g S = _; rw [← funext rep,boolFourierCoeff_sum_mul_cubeChi]
  refine ⟨coeff,?_,?_⟩
  · simp_rw [coeff]
    calc _ ≤ ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T ∩ J = S, |a T| := by
           apply sum_le_sum; intro S _; dsimp [c]
           apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro T _
           rcases cubeChi_eq_one_or_neg_one (T \ J) z with e|e <;> simp [e]
         _ = _ := sum_fiberwise_of_maps_to (fun T _ => mem_univ (T ∩ J)) _
  · let A := univ.filter (fun T => a T ≠ 0)
    have sub : univ.filter (fun S => b S ≠ 0) ⊆ A.image (fun T => T ∩ J) := by
      intro S hs; by_contra h
      apply (mem_filter.mp hs).2; rw [coeff]; apply sum_eq_zero; intro T hT
      by_cases ne : a T = 0
      · simp [ne]
      · exact (h (mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,ne⟩,(mem_filter.mp hT).2⟩)).elim
    exact (card_le_card sub).trans card_image_le

end BooleanCube
