/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.SubmoduleFactorIntegralBoundaryTests
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A nonflat coefficient from the filtration quotient

The coefficient module is the final quotient `ℤ/Q`. Its nonzero class of one is killed by two,
proving intrinsic nonflatness. Tensoring
the injective middle scalar-two coefficient with this module kills a
nonzero pure tensor. The witness is read through the bottom
Quotient equivalence and tensor unitor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open scoped TensorProduct

namespace MathlibExtTest.SubmoduleFactorNonflatCoefficient

open MathlibExtTest.SubmoduleFactorIntegralBoundary

/-- **The coefficient module is the final filtration quotient.**
It has its integral module action and no chosen quotient model.
-/
abbrev N := ℤ ⧸ Q

/-- **The coefficient module is intrinsically nonflat over the integers.**
Its nonzero class of one is killed by the regular scalar two.
flat-module regular-scalar injectivity gives the contradiction.
-/
theorem final_quotient_nonflat : ¬ Module.Flat ℤ N := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := N) hr
  change Function.Injective (fun x : N => (2 : ℤ) • x) at hi
  exact oneFinal_nonzero (hi (oneFinal_two_zero.trans (smul_zero (2 : ℤ)).symm))

/-- **The tensor witness uses the final and middle classes of one.**
It lies in the tensor module of the filtration quotients.
-/
def w : N ⊗[ℤ] (ℤ ⧸ P) := oneFinal ⊗ₜ[ℤ] oneMiddle

/-- **The middle quotient is isomorphic to the integer module.**
Its denominator is the zero submodule.
-/
abbrev middleReader : (ℤ ⧸ P) →ₗ[ℤ] ℤ :=
  (P.quotEquivOfEqBot rfl).toLinearMap

/-- **The tensor-unit map sends the witness to its nonzero quotient class.**
It uses the quotient-by-zero isomorphism followed by the tensor right unitor.
-/
theorem w_reader :
    (TensorProduct.rid ℤ N)
      (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N) middleReader w) = oneFinal := by
  rw [w, TensorProduct.map_tmul, LinearMap.id_apply]
  change (TensorProduct.rid ℤ N) (oneFinal ⊗ₜ[ℤ] (1 : ℤ)) = oneFinal
  rw [TensorProduct.rid_tmul, one_smul]

/-- **The pure tensor witness is nonzero in the tensor module.**
Its image under the tensor-unit map is the nonzero quotient class of one.
-/
theorem w_nonzero : w ≠ 0 := by
  intro hw
  have hr := congrArg (fun x : N ⊗[ℤ] (ℤ ⧸ P) =>
    (TensorProduct.rid ℤ N) (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N) middleReader x)) hw
  rw [w_reader, map_zero, map_zero] at hr
  exact oneFinal_nonzero hr

/-- **Tensoring the middle scalar-two coefficient kills the same nonzero witness.**
Tensor balance moves the scalar to the final coefficient class,
where two annihilates it.
-/
theorem tensor_middle_two_w_zero :
    TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N) (coefficient 2).τ₂.hom w = 0 := by
  rw [w, TensorProduct.map_tmul, LinearMap.id_apply]
  change oneFinal ⊗ₜ[ℤ] ((coefficient 2).τ₂ oneMiddle) = 0
  rw [coefficient_middle_apply, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', oneFinal_two_zero, TensorProduct.zero_tmul]

/-- **The tensor coefficient destroys this middle-map injectivity.**
The middle coefficient is injective, but its tensor map identifies
the nonzero witness with zero.
-/
theorem tensor_middle_two_not_injective :
    ¬ Function.Injective (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N)
      (coefficient 2).τ₂.hom) := by
  intro hi
  exact w_nonzero (hi (by rw [tensor_middle_two_w_zero, map_zero]))

/-- **The injectivity, coefficient nonflatness and failure coexist.**
Every assertion uses the same filtration module, quotient coefficient
and scalar-two middle map. Nonflatness alone is not used to infer the failure.
-/
theorem original_injective_and_actual_nonflat_failure :
    Function.Injective (coefficient 2).τ₂ ∧ ¬ Module.Flat ℤ N ∧
      ¬ Function.Injective (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N)
        (coefficient 2).τ₂.hom) :=
  ⟨coefficient_two_middle_injective, final_quotient_nonflat, tensor_middle_two_not_injective⟩

end MathlibExtTest.SubmoduleFactorNonflatCoefficient
