/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonModuleLiftCriteria
public import MathlibExtTest.Algebra.Homology.NonflatWideJointLocalDiagramObstruction
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The actual nonflat finite comparison has an original nonzero homology class

The original tensor1⊗4 class in the mapped finite product kernel has no
original mapped wide-kernel preimage. The canonical native homology
obstruction therefore gives a genuine nonzero row-homology class.
Its actual native chart retains that original tensor representative, and
scalar-two kills it. No nonzero homology outcome is supplied as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatWideComparisonHomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient MathlibExtTest.NonflatWideJoint

/-- The actual original tensor target-kernel class has no mapped source-wide preimage. -/
theorem targetFour_has_no_original_lift :
    ¬ ∃ x : F.obj (wideJointKernel equations kernels),
      wideJointKernelComparison F equations kernels x = targetFour := by
  rintro ⟨x, hx⟩
  have h : wideJointKernelComparison F equations kernels = 0 :=
    mappedOriginalWide_isZero.eq_of_src _ _
  rw [h] at hx
  change (0 : kernel (Pi.lift (fun i => F.map (equations i)))) = targetFour at hx
  exact targetFour_nonzero hx.symm

/-- The retained original target four-class gives actual native comparison-row homology. -/
def originalHomologyFour : (wideKernelComparisonRow F equations kernels).homology :=
  wideKernelComparisonObstruction F equations kernels targetFour

/-- The actual original comparison-row homology class is genuinely nonzero. -/
theorem originalHomologyFour_nonzero : originalHomologyFour ≠ 0 :=
  wideKernelComparisonObstruction_nonzero_of_no_original_lift F equations kernels
    targetFour targetFour_has_no_original_lift

/-- The canonical native chart retains the actual chosen comparison-cokernel class. -/
theorem originalHomologyFour_native_class :
    (wideKernelComparisonRow F equations kernels).homologyIsoCokernelLift.hom
      originalHomologyFour =
        cokernel.π (wideJointKernelComparison F equations kernels) targetFour :=
  congrArg (fun m => m targetFour)
    (wideKernelComparisonObstruction_native_projection F equations kernels)

/-- The original tensor representative is killed by scalar-two through its actual mapped
equation. -/
theorem originalTensor_two_zero : (2 : ℤ) • w = 0 := by
  have h : F.map b w = 0 := w_joint_equations.1
  have hb : F.map b = (2 : ℤ) • 𝟙 (F.obj Z) := by
    rw [b, F.map_zsmul, F.map_id]
  rw [hb] at h
  change (2 : ℤ) • w = 0 at h
  exact h

/-- The actual original target joint-kernel class is killed by scalar-two. -/
theorem targetFour_two_zero : (2 : ℤ) • targetFour = 0 := by
  let i := kernel.ι (Pi.lift (fun i => F.map (equations i)))
  have hi : Mono i := inferInstance
  apply (ModuleCat.mono_iff_injective i).mp hi
  change i.hom ((2 : ℤ) • targetFour) = i.hom 0
  rw [map_smul, targetFour_value, originalTensor_two_zero, map_zero]

/-- The actual native comparison-row homology obstruction retains the original scalar-two
torsion. -/
theorem originalHomologyFour_two_zero : (2 : ℤ) • originalHomologyFour = 0 := by
  change (2 : ℤ) • wideKernelComparisonObstruction F equations kernels targetFour = 0
  rw [← (wideKernelComparisonObstruction F equations kernels).hom.map_smul,
    targetFour_two_zero, map_zero]

/-- The actual original nonflat row is not exact, because its genuine homology class survives. -/
theorem originalComparisonRow_not_exact :
    ¬ (wideKernelComparisonRow F equations kernels).Exact := by
  intro h
  have he := (wideKernelComparisonRow_exact_iff_epi F equations kernels).mp h
  exact tensorWideComparison_not_epi he

/-- The actual original comparison defect object is nonzero. -/
theorem originalComparisonDefect_not_isZero :
    ¬ IsZero (wideKernelComparisonDefect F equations kernels) := by
  intro h
  exact originalComparisonRow_not_exact
    ((wideKernelComparisonRow_exact_iff_isZero_defect F equations kernels).mpr h)

/-- The actual source tensor comparison retains nonzero homology, native chart values and
torsion. -/
theorem original_nonflat_native_homology_controls :
    originalHomologyFour ≠ 0 ∧ (2 : ℤ) • originalHomologyFour = 0 ∧
      ¬ (wideKernelComparisonRow F equations kernels).Exact ∧
        ¬ IsZero (wideKernelComparisonDefect F equations kernels) :=
  ⟨originalHomologyFour_nonzero, originalHomologyFour_two_zero,
    originalComparisonRow_not_exact, originalComparisonDefect_not_isZero⟩

end MathlibExtTest.NonflatWideComparisonHomology

