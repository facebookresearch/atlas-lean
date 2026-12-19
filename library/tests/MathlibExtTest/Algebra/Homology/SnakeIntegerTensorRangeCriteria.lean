/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.ScalarAnnihilationMaps
public import MathlibExtTest.Algebra.Homology.SnakeIntegerTwoStageCoefficients

/-!
# Range-based zero criteria for the integral two-stage boundary

The integral boundary is annihilated by two. The residues modulo three
are annihilated by three, so the identity `3-2=1` forces the tensor image
of this boundary to vanish. The same criterion applies to the nonzero
first coefficient boundary. It uses only an annihilator of the morphism,
allowing its target module to have unrelated elements.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.SnakeIntegerTensorRangeCriteria

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

open MathlibExtTest.SnakeIntegerBoundary (snake two_delta)
open MathlibExtTest.SnakeIntegerTensorTwoBoundary (coefficientSnake coefficient_delta_ne_zero)
open MathlibExtTest.SnakeIntegerTensorCoefficients (V₃ tensorThree)
open MathlibExtTest.SnakeIntegerTwoStageCoefficients (first_cokernel_two_zero)

/-- The range annihilator of the integral boundary forces its tensor-three image to vanish.

\(2\delta=0\ \Longrightarrow\ T_3(\delta)=0\).

Source: derived here. -/
theorem map_integral_boundary_zero_from_range : tensorThree.map snake.δ = 0 := by
  exact ModuleCat.tensorLeft_map_eq_zero_of_annihilating_range V₃
    snake.L₀.X₃ snake.L₃.X₁ snake.δ (3 : ℤ) 2 1 (-1) (by norm_num)
    (fun a : ZMod 3 => by norm_num [zsmul_eq_mul]) two_delta

/-- The first coefficient boundary is annihilated by two as a morphism.

\(2\delta_{T_2}=0\).

Source: derived here. -/
theorem first_boundary_two_zero : (2 : ℤ) • coefficientSnake.δ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • coefficientSnake.δ x = 0
  exact first_cokernel_two_zero _

/-- Its morphism annihilator already suffices to kill the second-stage image.

\(2\delta_{T_2}=0\ \Longrightarrow\ T_3(\delta_{T_2})=0\).

Source: derived here. -/
theorem map_first_boundary_zero_from_range : tensorThree.map coefficientSnake.δ = 0 := by
  exact ModuleCat.tensorLeft_map_eq_zero_of_annihilating_range V₃
    coefficientSnake.L₀.X₃ coefficientSnake.L₃.X₁ coefficientSnake.δ
    (3 : ℤ) 2 1 (-1) (by norm_num)
    (fun a : ZMod 3 => by norm_num [zsmul_eq_mul]) first_boundary_two_zero

/-- The range criterion kills a genuinely nonzero first-stage coefficient boundary.

\(\delta_{T_2}\ne0,\qquad T_3(\delta_{T_2})=0\).

Source: derived here. -/
theorem nonzero_boundary_killed_by_range_criterion :
    coefficientSnake.δ ≠ 0 ∧ tensorThree.map coefficientSnake.δ = 0 :=
  ⟨coefficient_delta_ne_zero, map_first_boundary_zero_from_range⟩

end MathlibExtTest.SnakeIntegerTensorRangeCriteria
