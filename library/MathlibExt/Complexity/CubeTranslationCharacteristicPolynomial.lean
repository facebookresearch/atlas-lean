/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Matrix Polynomial
open scoped BigOperators

/-- **The characteristic polynomial of uniform cube convolution splits over its Walsh values.**
Form the translation matrix with entry $h(xy)/2^n$ at $(x,y)$. Its characteristic polynomial
has one linear factor per frequency, with repeated coefficients counted separately. Its
determinant is the product of all the coefficients, so a missing frequency is equivalent
to singularity, including in dimension zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, gives the Walsh coefficients of convolution. The
finite matrix characteristic polynomial, determinant and singularity criterion, counting every
frequency with multiplicity and using the uniform normalization, are proved here. -/
theorem cube_translation_characteristic_polynomial {n : ℕ} (h : BoolCube n → ℝ) :
    let c := boolFourierCoeff n h
    let K : Matrix (BoolCube n) (BoolCube n) ℝ := fun x y => h (cubeMul x y)/(2:ℝ)^n
    K.charpoly=(∏ S : Finset (Fin n), (Polynomial.X-Polynomial.C (c S))) ∧
      K.det=(∏ S,c S) ∧ (K.det=0 ↔ ∃ S,c S=0) := by
  classical
  intro c K
  let A : Matrix (BoolCube n) (Finset (Fin n)) ℝ := fun x S => cubeChi n S x
  let B : Matrix (Finset (Fin n)) (BoolCube n) ℝ := fun S y => c S*cubeChi n S y/(2:ℝ)^n
  have ab : A*B=K := by
    ext x y; rw [Matrix.mul_apply]; dsimp only [A,B,K]
    rw [←sum_boolFourierCoeff_mul_cubeChi h (cubeMul x y),sum_div]
    apply sum_congr rfl; intro S _; rw [cubeChi_cubeMul]; dsimp only [c]; ring
  have ba : B*A=diagonal c := by
    ext S T; rw [Matrix.mul_apply]; dsimp only [A,B]
    simp_rw [div_mul_eq_mul_div,mul_assoc,←sum_div,←mul_sum]
    rw [sum_cubeChi_mul_cubeChi_eq_ite]; by_cases eq : S=T
    · subst T; simp
    · simp [eq]
  have card : Fintype.card (BoolCube n)=Fintype.card (Finset (Fin n)) := by simp
  have poly : K.charpoly=(diagonal c).charpoly := by
    rw [←ab,charpoly_mul_comm_of_le A B card.ge,card,Nat.sub_self,pow_zero,one_mul,ba]
  have det : K.det=(diagonal c).det := by
    rw [det_eq_sign_charpoly_coeff K,poly,card,←det_eq_sign_charpoly_coeff]
  rw [det_diagonal] at det
  exact ⟨poly.trans (charpoly_diagonal c),det,by rw [det,prod_eq_zero_iff]; simp⟩

end BooleanCube
