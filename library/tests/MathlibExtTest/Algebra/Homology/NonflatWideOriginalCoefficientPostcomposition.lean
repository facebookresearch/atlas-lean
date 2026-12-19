/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonOriginalScalarCoefficients
public import MathlibExt.Algebra.Homology.WideComparisonPostcompositionCoefficientCubes
public import MathlibExtTest.Algebra.Homology.NonflatWideMappedOriginalRowHomology

/-!
# An original monic integer coefficient loses monicity after actual tensor postcomposition

Scalar-two on the original common integer module is monic and nonzero.
Its actual coefficient row and mapped row retain the original squares.
The earned postcomposition homology cube identifies its action on the
genuine nonzero mapped-row four-class, which it kills. The actual tensor
common coefficient also kills the original nonzero tensor point.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatWideOriginalCoefficients

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient MathlibExtTest.NonflatWideJoint
open MathlibExtTest.NonflatWideComparisonHomology MathlibExtTest.NonflatWideMappedRow

/-- The actual common coefficient is the original integer scalar-two morphism. -/
def commonCoefficient : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

/-- The original target coefficients retain scalar-two on each heterogeneous carrier. -/
def targetCoefficients (i : Index) : targets i ⟶ targets i := (2 : ℤ) • 𝟙 (targets i)

/-- Original scalar coefficients earn the actual independent equation squares. -/
theorem originalCoefficientSquares (i : Index) :
    equations i ≫ targetCoefficients i = commonCoefficient ≫ equations i := by
  simp only [targetCoefficients, commonCoefficient, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

/-- The original common scalar coefficient is monic on the actual integer module. -/
theorem originalCommonCoefficient_mono : Mono commonCoefficient := by
  change Mono b
  exact first_equation_mono

/-- The original common coefficient is nonzero before tensor mapping. -/
theorem originalCommonCoefficient_nonzero : commonCoefficient ≠ 0 := by
  intro h
  have hc := congrArg (fun m : Z ⟶ Z => m (1 : ℤ)) h
  change (2 : ℤ) = 0 at hc
  exact (by decide : (2 : ℤ) ≠ 0) hc

/-- The original coefficient row uses the actual native identity-functor comparison row. -/
def originalCoefficientRowMap : originalRow ⟶ originalRow :=
  wideKernelComparisonRowMap (𝟭 (ModuleCat.{0} ℤ)) equations kernels equations kernels
    kernelLimits commonCoefficient targetCoefficients originalCoefficientSquares

/-- Tensor maps the actual original coefficient row through native mapShortComplex. -/
def mappedCoefficientRowMap : mappedOriginalRow ⟶ mappedOriginalRow :=
  F.mapShortComplex.map originalCoefficientRowMap

/-- The actual tensor comparison row retains those same original integer coefficients. -/
def tensorCoefficientRowMap :
    wideKernelComparisonRow F equations kernels ⟶ wideKernelComparisonRow F equations kernels :=
  wideKernelComparisonRowMap F equations kernels equations kernels kernelLimits
    commonCoefficient targetCoefficients originalCoefficientSquares

/-- Original additive scalar coefficients retain the actual scalar-two native homology map. -/
theorem tensorCoefficientRowMap_homology :
    ShortComplex.homologyMap tensorCoefficientRowMap =
      (2 : ℤ) • 𝟙 (wideKernelComparisonRow F equations kernels).homology :=
  wideKernelComparisonHomologyMap_scalar_identity F equations kernels kernelLimits 2

/-- The actual postcomposition coefficient cube retains the native original row maps. -/
theorem mappedCoefficientRowMap_postcompose_cube :
    mappedCoefficientRowMap ≫
      wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels =
        wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels ≫
          tensorCoefficientRowMap :=
  wideKernelComparisonRowPostcompose_coefficient_cube (𝟭 (ModuleCat.{0} ℤ)) F
    equations kernels equations kernels kernelLimits commonCoefficient targetCoefficients
    originalCoefficientSquares

/-- The actual native homology coefficient cube retains the original mapped coefficient. -/
theorem mappedCoefficientRowMap_homology_cube :
    ShortComplex.homologyMap mappedCoefficientRowMap ≫
      ShortComplex.homologyMap
        (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels) =
      ShortComplex.homologyMap
        (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels) ≫
          ShortComplex.homologyMap tensorCoefficientRowMap := by
  simpa only [ShortComplex.homologyMap_comp] using
    congrArg ShortComplex.homologyMap mappedCoefficientRowMap_postcompose_cube

/-- The original coefficient kills the genuine nonzero class in actual mapped-row homology. -/
theorem mappedCoefficientRowMap_original_four_zero :
    ShortComplex.homologyMap mappedCoefficientRowMap mappedOriginalFour = 0 := by
  letI := originalPostcompose_homology_isIso
  let m := ShortComplex.homologyMap
    (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels)
  have hm : Mono m := inferInstance
  apply (ModuleCat.mono_iff_injective m).mp hm
  have hc := congrArg (fun a => a mappedOriginalFour) mappedCoefficientRowMap_homology_cube
  change m (ShortComplex.homologyMap mappedCoefficientRowMap mappedOriginalFour) =
    ShortComplex.homologyMap tensorCoefficientRowMap (m mappedOriginalFour) at hc
  rw [mappedOriginalFour_value, tensorCoefficientRowMap_homology] at hc
  change m (ShortComplex.homologyMap mappedCoefficientRowMap mappedOriginalFour) =
    (2 : ℤ) • originalHomologyFour at hc
  exact hc.trans (originalHomologyFour_two_zero.trans (map_zero m).symm)

/-- Actual coefficient homology is not monic, witnessed by the original nonzero mapped class. -/
theorem mappedCoefficientRowMap_homology_not_mono :
    ¬ Mono (ShortComplex.homologyMap mappedCoefficientRowMap) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  exact mappedOriginalFour_nonzero
    (hi (mappedCoefficientRowMap_original_four_zero.trans (map_zero _).symm))

/-- Tensor mapping kills the original nonzero four-point under the actual common coefficient. -/
theorem tensorCommonCoefficient_original_four_zero : F.map commonCoefficient w = 0 := by
  change F.map b w = 0
  exact w_joint_equations.1

/-- The actual tensor common coefficient loses original monicity. -/
theorem tensorCommonCoefficient_not_mono : ¬ Mono (F.map commonCoefficient) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  exact w_nonzero (hi (tensorCommonCoefficient_original_four_zero.trans (map_zero _).symm))

/-- Original monic coefficients and earned finite postcomposition coexist with class loss. -/
theorem actual_original_coefficient_nonflat_controls :
    Mono commonCoefficient ∧ commonCoefficient ≠ 0 ∧
      ¬ Mono (F.map commonCoefficient) ∧ mappedOriginalFour ≠ 0 ∧
        ShortComplex.homologyMap mappedCoefficientRowMap mappedOriginalFour = 0 ∧
          ¬ Mono (ShortComplex.homologyMap mappedCoefficientRowMap) :=
  ⟨originalCommonCoefficient_mono, originalCommonCoefficient_nonzero,
    tensorCommonCoefficient_not_mono, mappedOriginalFour_nonzero,
    mappedCoefficientRowMap_original_four_zero, mappedCoefficientRowMap_homology_not_mono⟩

end MathlibExtTest.NonflatWideOriginalCoefficients
