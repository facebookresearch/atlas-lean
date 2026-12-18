/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyCoefficientCancellation
public import MathlibExtTest.Algebra.Homology.WideJointZModEightOriginalControls
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
meta import Mathlib.Tactic.FinCases

/-!
# Original ZMod8 coefficient defects have genuine native classes

Retain the original noncommuting finite family and its nonzero wide-four
point. The original common scalar-two coefficient is zero on the constrained
wide object, while the original ambient coefficient is nonidentity.
Native kernels, cokernels and homology of its actual coefficient row retain
genuine nonzero classes. Every chart uses an existing native constructor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightWideNativeDefects

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.ZModEightJointEquations MathlibExtTest.WideJointZModEight

/-- The original scalar-two coefficient is zero on all actual constrained wide coordinates. -/
theorem originalRestrictedCoefficient_zero :
    wideJointKernelι equations kernels ≫ u = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hb := congrArg (fun m => m x)
    (wideJointKernelι_component equations kernels (Sum.inl false : Index))
  have hc := congrArg (fun m => m x)
    (wideJointKernelι_component equations kernels (Sum.inl true : Index))
  change b (wideJointKernelι equations kernels x) = 0 at hb
  change c (wideJointKernelι equations kernels x) = 0 at hc
  have hy := congrArg (fun z : V => z 0) hb
  have hx := congrArg (fun z : V => z 1) hc
  change (2 : R) * (wideJointKernelι equations kernels x) 1 = 0 at hy
  change (2 : R) * (wideJointKernelι equations kernels x) 0 = 0 at hx
  change (2 : ℤ) • wideJointKernelι equations kernels x = 0
  apply funext
  intro i
  fin_cases i
  · simpa only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul] using hx
  · simpa only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul] using hy

/-- Original constrained common-coefficient vanishing gives the actual zero wide map. -/
theorem originalWideCoefficient_zero : wideCoefficient = 0 :=
  (wideJointKernelMap_eq_zero_iff equations kernels equations kernels kernelLimits u
    targetCoefficient coefficientSquares).mpr originalRestrictedCoefficient_zero

/-- The original ambient coefficient is still nonidentity and not a zero ambient coefficient. -/
theorem originalAmbientCoefficient_nonzero : u ≠ 0 := by
  intro h
  exact coefficient_values.1 (by rw [h]; rfl)

/-- The original nonzero wide point earns a class in the actual chosen coefficient kernel. -/
def coefficientKernelFour : kernel wideCoefficient :=
  (ModuleCat.kernelIsoKer wideCoefficient).inv ⟨wideFour, by exact wideCoefficient_four_zero⟩

/-- The chosen native coefficient-kernel inclusion retains the original nonzero wide point. -/
theorem coefficientKernelFour_value : kernel.ι wideCoefficient coefficientKernelFour = wideFour :=
  congrArg (fun m => m ⟨wideFour, by exact wideCoefficient_four_zero⟩)
    (ModuleCat.kernelIsoKer_inv_kernel_ι wideCoefficient)

/-- The actual original coefficient-kernel class is genuinely nonzero. -/
theorem coefficientKernelFour_nonzero : coefficientKernelFour ≠ 0 := by
  intro h
  apply wideFour_nonzero
  calc
    wideFour = kernel.ι wideCoefficient coefficientKernelFour := coefficientKernelFour_value.symm
    _ = kernel.ι wideCoefficient 0 := congrArg (kernel.ι wideCoefficient) h
    _ = 0 := map_zero _

/-- The original wide point has an actual chosen coefficient-cokernel class. -/
def coefficientCokernelFour : cokernel wideCoefficient := cokernel.π wideCoefficient wideFour

/-- Original coefficient-zero universality gives an invertible chosen native quotient projection. -/
theorem coefficientCokernelProjection_isIso : IsIso (cokernel.π wideCoefficient) :=
  CokernelCofork.IsColimit.isIso_π _ (cokernelIsCokernel wideCoefficient)
    originalWideCoefficient_zero

/-- The original chosen coefficient-cokernel class is genuinely nonzero. -/
theorem coefficientCokernelFour_nonzero : coefficientCokernelFour ≠ 0 := by
  letI := coefficientCokernelProjection_isIso
  intro h
  apply wideFour_nonzero
  exact (ModuleCat.mono_iff_injective (cokernel.π wideCoefficient)).mp inferInstance
    (h.trans (map_zero (cokernel.π wideCoefficient)).symm)

/-- The original coefficient map and zero continuation form an actual native short complex. -/
def coefficientRow : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk wideCoefficient (0 : wideJointKernel equations kernels ⟶
    wideJointKernel equations kernels) comp_zero

/-- The actual native zero-row homology data retains the original constrained wide object. -/
abbrev coefficientHomologyData : coefficientRow.HomologyData :=
  ShortComplex.HomologyData.ofZeros coefficientRow
    (by exact originalWideCoefficient_zero) (by rfl)

/-- The original nonzero wide point has a canonical actual native row-homology class. -/
def coefficientHomologyFour : coefficientRow.homology :=
  coefficientHomologyData.left.homologyIso.inv wideFour

/-- The actual native homology chart retains the original nonzero wide-four coordinate. -/
theorem coefficientHomologyFour_value :
    coefficientHomologyData.left.homologyIso.hom coefficientHomologyFour = wideFour :=
  congrArg (fun m => m wideFour) coefficientHomologyData.left.homologyIso.inv_hom_id

/-- The actual original coefficient-row homology class is genuinely nonzero. -/
theorem coefficientHomologyFour_nonzero : coefficientHomologyFour ≠ 0 := by
  intro h
  apply wideFour_nonzero
  calc
    wideFour = coefficientHomologyData.left.homologyIso.hom coefficientHomologyFour :=
      coefficientHomologyFour_value.symm
    _ = coefficientHomologyData.left.homologyIso.hom 0 :=
      congrArg coefficientHomologyData.left.homologyIso.hom h
    _ = 0 := map_zero _

/-- Actual native coefficient defects retain noncommutation, ambient action and nonzero classes. -/
theorem original_native_coefficient_defect_controls :
    b ≫ c ≠ c ≫ b ∧ u ≠ 0 ∧ coefficientKernelFour ≠ 0 ∧
      coefficientCokernelFour ≠ 0 ∧ coefficientHomologyFour ≠ 0 :=
  ⟨operators_noncommute, originalAmbientCoefficient_nonzero, coefficientKernelFour_nonzero,
    coefficientCokernelFour_nonzero, coefficientHomologyFour_nonzero⟩

end MathlibExtTest.ZModEightWideNativeDefects

