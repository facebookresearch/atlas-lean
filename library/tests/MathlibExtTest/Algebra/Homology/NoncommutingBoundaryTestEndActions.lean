/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.FreeTestTensorBoundaryLifts
public import MathlibExt.Algebra.Homology.EndLinearBoundaryHomRow

/-!
# A noncommuting native test-object action on a boundary target

Two integer shears act by native opposite-endomorphism precomposition on maps from the
free two-coordinate test object. Their ordered actions on the original nonzero tensor
kernel target differ at the vector (1,0). This tests the native action order while the
endomorphism-linear Hom boundary row retains that same module structure.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits TensorEightFourNonprojectiveBoundary

namespace NoncommutingBoundaryTestEndActions

abbrev P := ModuleCat.of ℤ (ℤ × ℤ)

/-- The upper shear adds the second original coordinate to the first. -/
def upperLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  ((LinearMap.fst ℤ ℤ ℤ) + LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ)

/-- The lower shear adds the first original coordinate to the second. -/
def lowerLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  (LinearMap.fst ℤ ℤ ℤ).prod ((LinearMap.fst ℤ ℤ ℤ) + LinearMap.snd ℤ ℤ ℤ)

/-- The upper integer shear is wrapped as the native test-object endomorphism. -/
def upper : End P := .of (ModuleCat.ofHom upperLinear)

/-- The lower integer shear is wrapped as the native test-object endomorphism. -/
def lower : End P := .of (ModuleCat.ofHom lowerLinear)

/-- The first coordinate gives the original modulo-two tensor kernel target. -/
def testTarget : P ⟶ kernel (T.map q) :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) ≫ FreeTestTensorBoundaryLifts.quotientTest ≫ targetKernel

/-- Upper-then-lower native precomposition retains the unit tensor kernel coordinate. -/
theorem upper_lower_unit :
    (MulOpposite.op upper • (MulOpposite.op lower • testTarget)) (1, 0) =
      targetKernel (1 : ZMod 2) := by
  rfl

/-- Reversing the native shear action sends that original test vector to a zero coordinate. -/
theorem lower_upper_unit :
    (MulOpposite.op lower • (MulOpposite.op upper • testTarget)) (1, 0) = 0 := by
  change targetKernel (0 : ZMod 2) = 0
  exact map_zero _

/-- The retained target unit is nonzero by the original doubled tensor readout. -/
theorem targetKernel_unit_ne_zero : targetKernel (1 : ZMod 2) ≠ 0 := by
  intro h
  have hi := congrArg (kernel.ι (T.map q)) h
  have hc := congrArg (fun f : M₂ ⟶ T.obj M₈ => f (1 : ZMod 2)) targetKernel_ι
  change (kernel.ι (T.map q)) (targetKernel (1 : ZMod 2)) = targetRaw (1 : ZMod 2) at hc
  rw [hc, map_zero, targetRaw_unit] at hi
  exact TensorEightFourNativeChart.double_ne_zero hi

/-- The native opposite-endomorphism actions do not commute on the same boundary target. -/
theorem ordered_actions_ne :
    MulOpposite.op upper • (MulOpposite.op lower • testTarget) ≠
      MulOpposite.op lower • (MulOpposite.op upper • testTarget) := by
  intro h
  have hu := congrArg (fun f : P ⟶ kernel (T.map q) => f (1, 0)) h
  rw [upper_lower_unit, lower_upper_unit] at hu
  exact targetKernel_unit_ne_zero hu

/-- The underlying coefficient elements are noncommuting in the actual opposite
endomorphism ring. -/
theorem opposite_coefficients_noncommute :
    MulOpposite.op upper * MulOpposite.op lower ≠
      MulOpposite.op lower * MulOpposite.op upper := by
  intro h
  apply ordered_actions_ne
  simpa only [mul_smul] using congrArg (fun r : (End P)ᵐᵒᵖ => r • testTarget) h

end NoncommutingBoundaryTestEndActions
