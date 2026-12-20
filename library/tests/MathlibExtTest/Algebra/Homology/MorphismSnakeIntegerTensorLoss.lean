/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.MorphismSnakeIntegerBoundary
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.ZMod.Basic

/-!
# Actual tensor loss of the nonsplit integral row inclusion

Tensoring the integer doubling map on the right with ZMod2 kills the nonzero
pure unit tensor. The original row inclusion is monic but its tensor image is
not monic. This is a concrete obstruction to applying a short-exact-row theorem
to the tensor image: no preservation or target-exactness premise is assumed.
The integral Snake boundary remains the nonzero boundary proved separately.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.MorphismSnakeIntegerTensorLoss

open MathlibExtTest.MorphismSnakeIntegerBoundary

abbrev modTwoModule : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The actual native functor tensors on the right with the nonzero mod-two module. -/
abbrev tensorModTwo : ModuleCat ℤ ⥤ ModuleCat ℤ :=
  MonoidalCategory.tensorRight modTwoModule

/-- The pure tensor of the two unit vectors in the actual tensor object. -/
def unitTensor : tensorModTwo.obj integerModule :=
  (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The chosen pure tensor is nonzero by the native tensor-unit chart. -/
theorem unitTensor_ne_zero : unitTensor ≠ 0 := by
  intro h
  have hp := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
  have hz : (1 : ZMod 2) = 0 := by
    simpa only [unitTensor, TensorProduct.lid_tmul, one_smul, map_zero] using hp
  exact (by decide : (1 : ZMod 2) ≠ 0) hz

/-- The actual tensor image of doubling kills the nonzero pure unit tensor. -/
theorem tensorDouble_unitTensor :
    (tensorModTwo.map integerDouble) unitTensor = 0 := by
  change integerDouble (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  have htwo : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  calc
    integerDouble (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) =
        ((2 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ZMod 2) := by
      simp only [integerDouble_apply, zsmul_eq_mul]
    _ = (1 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ZMod 2)) :=
      TensorProduct.smul_tmul _ _ _
    _ = 0 := by rw [htwo, TensorProduct.tmul_zero]

/-- Tensoring loses the monicity of the original integer doubling map. -/
theorem tensorDouble_not_mono : ¬ Mono (tensorModTwo.map integerDouble) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective (tensorModTwo.map integerDouble)).1 h
  have hp : (tensorModTwo.map integerDouble) unitTensor =
      (tensorModTwo.map integerDouble) 0 := by
    rw [tensorDouble_unitTensor, map_zero]
  exact unitTensor_ne_zero (hinj hp)

/-- The actual original short exact row inclusion is monic before tensoring. -/
theorem original_row_inclusion_mono : Mono integerRow.f :=
  inferInstanceAs (Mono integerDouble)

/-- The tensor image of that same row inclusion is not monic. -/
theorem tensor_row_inclusion_not_mono : ¬ Mono (tensorModTwo.map integerRow.f) := by
  change ¬ Mono (tensorModTwo.map integerDouble)
  exact tensorDouble_not_mono

/-- The integral boundary still detects its nonzero unit class before the tensor loss. -/
theorem original_boundary_nonzero :
    integerBoundary (integerKernelWitness (1 : ℤ)) ≠ 0 := by
  rw [integerBoundary_detected.1]
  exact integerProjection_one_ne_zero

end MathlibExtTest.MorphismSnakeIntegerTensorLoss
