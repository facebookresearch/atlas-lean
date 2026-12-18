/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ZModEightJointEquationData
public import MathlibExt.Algebra.Homology.HeterogeneousJointSwap
public import MathlibExt.Algebra.Homology.JointKernelPullbackModel
public import MathlibExt.Algebra.Homology.JointCokernelPushoutModel

/-!
# Native joint Z8 classes retain noncommuting original equations

The original four vector lifts to a nonzero native joint-kernel element.
The original first-coordinate class is nonzero in the native joint
cokernel, detected by its earned universal descent. The same nonidentity
coefficient kills both values. Original order interchange and the
pullback/pushout lattice models retain the actual coordinate readouts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightJointEquations

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations

/-- The original four vector earns an element of the actual native joint kernel. -/
def kernelFour : jointKernel b c := (jointModuleKernelIso b c).inv ⟨k4, k4_values.2⟩

/-- The actual original joint-kernel inclusion reads the retained four vector. -/
theorem kernelFour_value : jointKernelι b c kernelFour = k4 :=
  congrArg (fun f : ModuleCat.of R (b.hom.ker ⊓ c.hom.ker) ⟶ U =>
    f ⟨k4, k4_values.2⟩) (jointModuleKernelIso_inv_ι b c)

/-- The original joint-kernel element is genuinely nonzero. -/
theorem kernelFour_nonzero : kernelFour ≠ 0 := by
  intro h
  have hv := congrArg (jointKernelι b c) h
  rw [kernelFour_value, map_zero] at hv
  exact k4_values.1 hv

/-- The actual scalar-two original coefficient is nonmonic on its full source module. -/
theorem coefficient_not_mono : ¬ Mono u := by
  intro h
  have hi := (ModuleCat.mono_iff_injective u).mp h
  exact k4_values.1 (hi (coefficient_values.2.trans (map_zero u).symm))

/-- The actual original coefficient retains a nonidentity source value. -/
theorem coefficient_not_identity : u ≠ 𝟙 U := by
  intro h
  have hv := congrArg (fun f : U ⟶ U => f e0) h
  exact (by decide : u e0 ≠ (𝟙 U) e0) hv

/-- The same original scalar-two coefficient kills the retained nonzero joint-kernel element. -/
theorem jointKernel_coefficient_kills_four :
    jointKernelMap b c b c u u u coefficient_squares.1 coefficient_squares.2 kernelFour = 0 := by
  have hi := (ModuleCat.mono_iff_injective (jointKernelι b c)).mp inferInstance
  apply hi
  have h := congrArg (fun f : jointKernel b c ⟶ U => f kernelFour)
    (jointKernelMap_ι b c b c u u u coefficient_squares.1 coefficient_squares.2)
  change jointKernelι b c
      (jointKernelMap b c b c u u u coefficient_squares.1 coefficient_squares.2 kernelFour) =
    u (jointKernelι b c kernelFour) at h
  rw [kernelFour_value, coefficient_values.2] at h
  simpa only [map_zero] using h

/-- The original first-coordinate vector gives an actual native joint-cokernel class. -/
def quotientE0 : jointCokernel b c := jointCokernelπ b c e0

/-- The original detector earns its actual descent out of the joint cokernel. -/
def quotientDetector : jointCokernel b c ⟶ ModuleCat.of R R :=
  jointCokernelDesc b c detector detector_annihilates.1 detector_annihilates.2

/-- The native joint quotient class has the retained nonzero detector value four. -/
theorem quotientDetector_value : quotientDetector quotientE0 = 4 := by
  have h := congrArg (fun f : U ⟶ ModuleCat.of R R => f e0)
    (jointCokernelπ_desc b c detector detector_annihilates.1 detector_annihilates.2)
  exact h.trans detector_e0

/-- The actual joint-cokernel class is nonzero before any expected quotient model is supplied. -/
theorem quotientE0_nonzero : quotientE0 ≠ 0 := by
  intro h
  have hv := congrArg quotientDetector h
  rw [quotientDetector_value, map_zero] at hv
  exact (by decide : (4 : R) ≠ 0) hv

/-- The same actual nonidentity coefficient kills the native joint-cokernel class. -/
theorem jointCokernel_coefficient_kills_class :
    jointCokernelMap b c b c u u u coefficient_squares.1 coefficient_squares.2 quotientE0 = 0 := by
  have h := congrArg (fun f : U ⟶ jointCokernel b c => f e0)
    (jointCokernelπ_map b c b c u u u coefficient_squares.1 coefficient_squares.2)
  change jointCokernelMap b c b c u u u coefficient_squares.1 coefficient_squares.2
    quotientE0 = jointCokernelπ b c (u e0) at h
  have hu : u e0 = b (![0, 1] : V) := by decide
  rw [hu] at h
  have hz := congrArg (fun f : U ⟶ jointCokernel b c => f (![0, 1] : V))
    (first_jointCokernelπ b c)
  exact h.trans hz

/-- Actual equation-order interchange retains the original nonzero four vector. -/
theorem jointKernel_swap_four_value :
    jointKernelι c b (jointKernelSwap b c kernelFour) = k4 := by
  have h := congrArg (fun f : jointKernel b c ⟶ U => f kernelFour) (jointKernelSwap_ι b c)
  exact h.trans kernelFour_value

/-- Actual image-order interchange retains the same original quotient representative. -/
theorem jointCokernel_swap_class_value :
    jointCokernelSwap b c quotientE0 = jointCokernelπ c b e0 :=
  congrArg (fun f : U ⟶ jointCokernel c b => f e0) (jointCokernelπ_swap b c)

/-- The actual native pullback meet model retains the original joint-kernel coordinate. -/
theorem pullback_four_value :
    kernelPullbackι b c ((jointKernelPullbackIso b c).hom kernelFour) = k4 := by
  have h := congrArg (fun f : jointKernel b c ⟶ U => f kernelFour)
    (jointKernelToPullback_ι b c)
  exact h.trans kernelFour_value

/-- The actual native pushout join model retains the same original quotient representative. -/
theorem pushout_class_value :
    (jointCokernelPushoutIso b c).hom quotientE0 = cokernelPushoutπ b c e0 :=
  congrArg (fun f : U ⟶ pushout (cokernel.π b) (cokernel.π c) => f e0)
    (jointCokernelπ_toPushout b c)

end MathlibExtTest.ZModEightJointEquations
