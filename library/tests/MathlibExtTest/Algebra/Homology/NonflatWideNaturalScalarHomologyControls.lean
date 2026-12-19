/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonHomologyScalarComponents
public import MathlibExtTest.Algebra.Homology.NonflatWideComparisonOriginalHomologyClass

/-!
# Actual nonflat tensor homology retains nonidentity natural scalar components

The original nonzero tensor-right Z8 homology class is killed by scalar
two. The native scalar natural transformation is nonzero and nonidentity
on the original tensor functor, but its actual homology map is not monic.
Scalar three fixes that same nonzero class through the actual row map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatWideNaturalScalars

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient MathlibExtTest.NonflatWideJoint
open MathlibExtTest.NonflatWideComparisonHomology

/-- The original scalar-two coefficient is the native integer natural transformation. -/
def scalarTwo : F ⟶ F := (2 : ℤ) • 𝟙 F

/-- The original scalar-three coefficient is the native integer natural transformation. -/
def scalarThree : F ⟶ F := (3 : ℤ) • 𝟙 F

/-- The actual scalar-two natural component kills the original nonzero tensor vector. -/
theorem scalarTwo_original_tensor_zero : scalarTwo.app Z w = 0 := by
  change (2 : ℤ) • w = 0
  exact originalTensor_two_zero

/-- The actual scalar-two natural component is not monic on the original tensor object. -/
theorem scalarTwo_original_component_not_mono : ¬ Mono (scalarTwo.app Z) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (scalarTwo.app Z)).mp h
  exact w_nonzero (hi (scalarTwo_original_tensor_zero.trans (map_zero _).symm))

/-- The original natural scalar-two transformation is genuinely different from identity. -/
theorem scalarTwo_not_identity : scalarTwo ≠ 𝟙 F := by
  intro h
  have hc := congrArg (fun a : F ⟶ F => a.app Z w) h
  change scalarTwo.app Z w = w at hc
  exact w_nonzero (hc.symm.trans scalarTwo_original_tensor_zero)

/-- The original tensor-one coordinate detects a nonzero scalar-two natural component. -/
theorem scalarTwo_original_unit_nonzero :
    scalarTwo.app Z ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8)) ≠ 0 := by
  intro h
  have hc := congrArg (TensorProduct.lid ℤ (ZMod 8)).hom h
  change (TensorProduct.lid ℤ (ZMod 8)).hom
    ((2 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8))) =
      (TensorProduct.lid ℤ (ZMod 8)).hom 0 at hc
  rw [map_smul, TensorProduct.lid_tmul, one_smul, map_zero] at hc
  change (2 : ZMod 8) = 0 at hc
  exact (by decide : (2 : ZMod 8) ≠ 0) hc

/-- The original scalar-two natural transformation is nonzero before observing homology. -/
theorem scalarTwo_nonzero : scalarTwo ≠ 0 := by
  intro h
  exact scalarTwo_original_unit_nonzero
    (congrArg (fun a : F ⟶ F => a.app Z ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8))) h)

/-- The native row transformation retains the actual original scalar-two coefficient. -/
theorem scalarTwo_original_row :
    wideKernelComparisonRowTransformation F F equations kernels scalarTwo =
      (2 : ℤ) • 𝟙 (wideKernelComparisonRow F equations kernels) :=
  wideKernelComparisonRowTransformation_scalar_id F equations kernels 2

/-- Actual native row homology retains the original scalar-two natural component. -/
theorem scalarTwo_original_homology :
    ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F F equations kernels scalarTwo) =
        (2 : ℤ) • 𝟙 (wideKernelComparisonRow F equations kernels).homology :=
  wideKernelComparisonHomology_scalar_id F equations kernels 2

/-- The original nonzero nonflat homology class is killed by the actual natural row map. -/
theorem scalarTwo_original_class_zero :
    ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F F equations kernels scalarTwo)
      originalHomologyFour = 0 := by
  rw [scalarTwo_original_homology]
  change (2 : ℤ) • originalHomologyFour = 0
  exact originalHomologyFour_two_zero

/-- The actual natural homology map is not monic, witnessed by the original nonzero class. -/
theorem scalarTwo_original_homology_not_mono :
    ¬ Mono (ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F F equations kernels scalarTwo)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  exact originalHomologyFour_nonzero
    (hi (scalarTwo_original_class_zero.trans (map_zero _).symm))

/-- The actual scalar-three natural component is different from identity on the original tensor. -/
theorem scalarThree_not_identity : scalarThree ≠ 𝟙 F := by
  intro h
  have hc := congrArg
    (fun a : F ⟶ F => (TensorProduct.lid ℤ (ZMod 8)).hom
      (a.app Z ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8)))) h
  change (TensorProduct.lid ℤ (ZMod 8)).hom
    ((3 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8))) = (1 : ZMod 8) at hc
  rw [map_smul, TensorProduct.lid_tmul, one_smul] at hc
  change (3 : ZMod 8) = 1 at hc
  exact (by decide : (3 : ZMod 8) ≠ 1) hc

/-- Original scalar-three natural components retain the actual native homology map. -/
theorem scalarThree_original_homology :
    ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F F equations kernels scalarThree) =
        (3 : ℤ) • 𝟙 (wideKernelComparisonRow F equations kernels).homology :=
  wideKernelComparisonHomology_scalar_id F equations kernels 3

/-- The nonidentity scalar-three natural coefficient fixes the original nonzero homology class. -/
theorem scalarThree_original_class_fixed :
    ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F F equations kernels scalarThree)
      originalHomologyFour = originalHomologyFour := by
  rw [scalarThree_original_homology]
  change (3 : ℤ) • originalHomologyFour = originalHomologyFour
  change ((2 : ℤ) + 1) • originalHomologyFour = originalHomologyFour
  rw [add_smul, originalHomologyFour_two_zero, one_smul, zero_add]

/-- The actual scalar-three homology map is nonzero on the original genuine class. -/
theorem scalarThree_original_homology_nonzero :
    ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F F equations kernels scalarThree) ≠ 0 := by
  intro h
  exact originalHomologyFour_nonzero
    (scalarThree_original_class_fixed.symm.trans (by rw [h]; rfl))

/-- Original nonflat scalar coefficients retain distinct ambient and actual class behavior. -/
theorem original_nonflat_natural_scalar_controls :
    scalarTwo ≠ 0 ∧ scalarTwo ≠ 𝟙 F ∧ scalarThree ≠ 𝟙 F ∧
      originalHomologyFour ≠ 0 ∧
        ShortComplex.homologyMap
          (wideKernelComparisonRowTransformation F F equations kernels scalarTwo)
          originalHomologyFour = 0 ∧
            ShortComplex.homologyMap
              (wideKernelComparisonRowTransformation F F equations kernels scalarThree)
              originalHomologyFour = originalHomologyFour :=
  ⟨scalarTwo_nonzero, scalarTwo_not_identity, scalarThree_not_identity,
    originalHomologyFour_nonzero, scalarTwo_original_class_zero,
    scalarThree_original_class_fixed⟩

end MathlibExtTest.NonflatWideNaturalScalars
