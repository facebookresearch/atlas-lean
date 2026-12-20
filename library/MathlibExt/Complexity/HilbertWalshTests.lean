/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped RealInnerProductSpace BigOperators

/-- **Cube Fourier inversion and energy conservation for inner-product-valued tests.**
Let two tests on the uniform $n$-bit cube take values in a real inner-product space.
Their Walsh coefficients are signed vector averages. Each test is recovered pointwise
by its Walsh expansion; the mean inner product of the tests equals the sum of the
inner products of matching coefficients. In particular, mean squared norm is the sum
of the squared coefficient norms. Neither target completeness nor finite dimension is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.58, p. 67, which defines the vector coefficients, and
Exercise 8.33(a), p. 240 (not read; unverified), which leaves the inversion, inner-product
identity and norm-square identity for inner-product-valued functions as an exercise; here they
are specialised to uniform bits and the Walsh characters. -/
theorem hilbert_walsh_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (f g : BoolCube n → V) :
    let c := fun (h : BoolCube n → V) (S : Finset (Fin n)) =>
      ((2 : ℝ) ^ n)⁻¹ • ∑ x, cubeChi n S x • h x
    (∀ x, (∑ S, cubeChi n S x • c f S) = f x) ∧
      (𝔼 x, ⟪f x, g x⟫) = (∑ S, ⟪c f S, c g S⟫) ∧
      (𝔼 x, ‖f x‖ ^ 2) = ∑ S, ‖c f S‖ ^ 2 := by
  classical
  intro c
  have inv (h : BoolCube n → V) x : (∑ S,cubeChi n S x • c h S)=h x := by
    dsimp only [c]; simp_rw [smul_comm (cubeChi n _ x) ((2:ℝ)^n)⁻¹,smul_sum,smul_smul]
    rw [sum_comm]; simp_rw [← sum_smul, ← mul_sum,sum_cubeChi_apply_mul_cubeChi_apply_eq_ite]
    simp [mul_ite,ite_smul]
  have inner (h u : BoolCube n → V) : (𝔼 x,⟪h x,u x⟫)=∑ S,⟪c h S,c u S⟫ := by
    have pair x : ⟪h x,u x⟫=∑ S,cubeChi n S x*⟪c h S,u x⟫ := by
      calc ⟪h x,u x⟫ = ⟪∑ S,cubeChi n S x • c h S,u x⟫ :=
             congrArg (fun v : V => ⟪v,u x⟫) (inv h x).symm
           _ = _ := by simp only [sum_inner,real_inner_smul_left]
    rw [expect_eq_sum_div_two_pow]; simp_rw [pair]; rw [sum_comm,sum_div]
    apply sum_congr rfl; intro S _; dsimp only [c]; rw [real_inner_smul_right,inner_sum]
    simp_rw [real_inner_smul_right]; ring
  refine ⟨inv f,inner f g,?_⟩; simpa only [real_inner_self_eq_norm_sq] using inner f f

end BooleanCube
