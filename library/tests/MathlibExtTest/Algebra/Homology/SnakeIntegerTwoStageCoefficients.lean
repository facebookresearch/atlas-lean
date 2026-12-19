/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.ScalarAnnihilation
public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientComposition
public import MathlibExtTest.Algebra.Homology.SnakeIntegerTensorCoefficients
public import MathlibExtTest.Algebra.Homology.SnakeIntegerTensorTwoBoundary

/-!
# A nonzero first coefficient boundary vanishes at the second stage

Tensoring the integral split-row snake diagram with `ℤ/2ℤ` leaves a
nonzero connecting map. Tensoring that coefficient diagram again with
`ℤ/3ℤ` kills it. The first coefficient cokernel has exponent two, and
three annihilates the second coefficient module; the identity `3-2=1`
makes their tensor product zero.

The raw comparison maps compose in the stated order and recover the
image of the original boundary under the composite coefficient functor.
No coefficient exactness or comparison isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.SnakeIntegerTwoStageCoefficients

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

open MathlibExtTest.SnakeIntegerBoundary (Z splitting snake)
open MathlibExtTest.SnakeIntegerTensorTwoBoundary
  (tensorTwo tensor_two_zero coefficientSnake coefficient_delta_ne_zero)
open MathlibExtTest.SnakeIntegerTensorCoefficients (tensorThree)

/-- The two successive tensor coefficient functors send every module element to zero.

\(z=0\quad\text{for }z\in(\mathbb Z/3)\otimes_{\mathbb Z}T_2(X)\).

Source: derived here. -/
theorem two_stage_tensor_zero (X : ModuleCat ℤ) (z : (tensorTwo ⋙ tensorThree).obj X) :
    z = 0 := by
  exact TensorProduct.eq_zero_of_annihilating_combination
    (3 : ℤ) 2 1 (-1) (by norm_num)
    (fun a : ZMod 3 => by norm_num [zsmul_eq_mul]) (tensor_two_zero X) z

/-- Every morphism mapped by the composite coefficient functor is zero.

\(T_3(T_2(f))=0\).

Source: derived here. -/
theorem two_stage_map_zero {X Y : ModuleCat ℤ} (f : X ⟶ Y) :
    (tensorTwo ⋙ tensorThree).map f = 0 := by
  ext x
  change tensorThree.map (tensorTwo.map f) x = 0
  exact two_stage_tensor_zero Y _

/-- The first coefficient cokernel is annihilated by two, using its epic projection.

\(2y=0\quad\text{for }y\in(\operatorname{coker}T_2(M))_1\).

Source: derived here. -/
theorem first_cokernel_two_zero (y : coefficientSnake.L₃.X₁) : (2 : ℤ) • y = 0 := by
  let π := coefficientSnake.v₂₃.τ₁
  have surj : Function.Surjective π := (ModuleCat.epi_iff_surjective π).1 inferInstance
  obtain ⟨x, rfl⟩ := surj y
  have h := congrArg (fun x => π.hom x) (tensor_two_zero Z x)
  simpa only [map_smul, map_zero] using h

/-- Tensoring the first coefficient cokernel with the residues modulo three makes it zero.

\(z=0\quad\text{for }z\in T_3((\operatorname{coker}T_2(M))_1)\).

Source: derived here. -/
theorem second_boundary_target_zero (z : tensorThree.obj coefficientSnake.L₃.X₁) : z = 0 := by
  exact TensorProduct.eq_zero_of_annihilating_combination
    (3 : ℤ) 2 1 (-1) (by norm_num)
    (fun a : ZMod 3 => by norm_num [zsmul_eq_mul]) first_cokernel_two_zero z

/-- The nonzero first-stage boundary has zero image under the second coefficient functor.

\(T_3(\delta_{T_2})=0\).

Source: derived here. -/
theorem map_first_boundary_zero : tensorThree.map coefficientSnake.δ = 0 := by
  ext x
  exact second_boundary_target_zero _

/-- The first-stage boundary is nonzero while its second-stage image is zero.

\(\delta_{T_2}\ne0,\qquad T_3(\delta_{T_2})=0\).

Source: derived here. -/
theorem nonzero_first_zero_second :
    coefficientSnake.δ ≠ 0 ∧ tensorThree.map coefficientSnake.δ = 0 :=
  ⟨coefficient_delta_ne_zero, map_first_boundary_zero⟩

/-- The second coefficient connecting map is zero because its epic cokernel projection
has zero source.

\(\delta_{T_3T_2}=0\).

Source: derived here. -/
theorem second_coefficient_boundary_zero :
    (coefficientSnake.coefficientImage tensorThree
      (splitting.map tensorTwo) (splitting.map tensorTwo)).δ = 0 := by
  let S := coefficientSnake.coefficientImage tensorThree
    (splitting.map tensorTwo) (splitting.map tensorTwo)
  ext x
  let π := S.v₂₃.τ₁
  have surj : Function.Surjective π := (ModuleCat.epi_iff_surjective π).1 inferInstance
  obtain ⟨y, hy⟩ := surj (S.δ x)
  have h : y = 0 := two_stage_tensor_zero Z y
  rw [← hy, h, map_zero]

/-- The same vanishing holds for the coefficient diagram of the composite functor.

\(\delta_{T_2\star T_3}=0\).

Source: derived here. -/
theorem composite_coefficient_boundary_zero :
    (snake.coefficientImage (tensorTwo ⋙ tensorThree) splitting splitting).δ = 0 := by
  change (coefficientSnake.coefficientImage tensorThree
    (splitting.map tensorTwo) (splitting.map tensorTwo)).δ = 0
  exact second_coefficient_boundary_zero

/-- The ordered two-stage raw comparison formula gives zero image of the original boundary.

\(T_3T_2(\delta)=T_3(\kappa_{2,3})\star\kappa^2_{3,3}\star
\delta_{T_3T_2}\star\zeta^2_{3,1}\star T_3(\zeta_{2,1})=0\).

Source: derived here. -/
theorem composite_boundary_chain_zero : (tensorTwo ⋙ tensorThree).map snake.δ = 0 := by
  rw [snake.map_δ_coefficientImage_comp tensorTwo tensorThree splitting splitting,
    composite_coefficient_boundary_zero, zero_comp, comp_zero, comp_zero]

end MathlibExtTest.SnakeIntegerTwoStageCoefficients
