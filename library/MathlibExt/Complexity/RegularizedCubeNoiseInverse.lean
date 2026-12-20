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
open Finset
open scoped BigOperators

/-- **A positive energy penalty gives a unique inverse-noise fit on the cube.**
For observed real data $f$, rate $r\in\mathbb R$ and penalty $\lambda>0$, minimize
$\mathbb E[(T_r g-f)^2]+\lambda\mathbb E[g^2]$. With $a_S=r^{|S|}$ the optimal coefficient is
$a_S\widehat f(S)/(a_S^2+\lambda)$. The minimum sums $\lambda\widehat f(S)^2/(a_S^2+\lambda)$;
the excess sums the squared coefficient errors with weights $a_S^2+\lambda$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, diagonalizes cube noise in the Walsh expansion;
here the noise kernel is used as a polynomial for every real $r$. The minimizer and its uniqueness
are Tikhonov (ridge) regularization, credited to Tikhonov and Phillips and, in finite-dimensional
form, to Hoerl and Kennard (1970) (not read; unverified), applied in this eigenbasis. The minimum
value and the weighted excess identity follow by completing the square in each Walsh
coefficient. -/
theorem regularized_cube_noise_inverse {n : ℕ} (f : BoolCube n → ℝ) (r l : ℝ) (hl : 0 < l) :
    let a := fun S : Finset (Fin n) => r^S.card
    let c := boolFourierCoeff n f
    let w := fun S => a S^2+l
    let v := fun S => a S*c S/w S
    let loss := fun g : BoolCube n → ℝ => (𝔼 x,(boolNoiseOp r g x-f x)^2)+l*(𝔼 x,g x^2)
    let M := ∑ S,l*c S^2/w S
    ∃ h, (∀ S,boolFourierCoeff n h S=v S) ∧ loss h=M ∧ ∀ g,
      loss g=M+(∑ S,w S*(boolFourierCoeff n g S-v S)^2) ∧ M ≤ loss g ∧ (loss g=M ↔ g=h) := by
  classical
  intro a c w v loss M
  let h := fun x => ∑ S,v S*cubeChi n S x
  have coeff S : boolFourierCoeff n h S=v S := boolFourierCoeff_sum_mul_cubeChi ..
  have pos S : 0 < w S := add_pos_of_nonneg_of_pos (sq_nonneg _) hl
  have complete S (z : ℝ) : (a S*z-c S)^2+l*z^2=l*c S^2/w S+w S*(z-v S)^2 := by
    dsimp only [v,w]; field_simp [(pos S).ne']; ring
  have identity g : loss g=M+(∑ S,w S*(boolFourierCoeff n g S-v S)^2) := by
    dsimp only [loss,M]
    rw [expect_sq_eq_sum_boolFourierCoeff_sq,expect_sq_eq_sum_boolFourierCoeff_sq,
      mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro S _; rw [boolFourierCoeff_sub,boolFourierCoeff_boolNoiseOp]
    exact complete S _
  refine ⟨h,coeff,by simp [identity,coeff],fun g => ⟨identity g,?_,?_⟩⟩
  · rw [identity]
    exact le_add_of_nonneg_right (sum_nonneg fun S _ => mul_nonneg (pos S).le (sq_nonneg _))
  · rw [identity,add_eq_left,
      sum_eq_zero_iff_of_nonneg fun S _ => mul_nonneg (pos S).le (sq_nonneg _)]
    constructor
    · intro van; apply boolFourierCoeff_injective; funext S; rw [coeff]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (van S (mem_univ _))).resolve_left (pos S).ne'))
    · rintro rfl S _; simp [coeff]

end BooleanCube
