/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonOriginalClassTransformation
public import MathlibExtTest.Algebra.Homology.NonflatWideComparisonOriginalHomologyClass
public import Mathlib.Data.ZMod.Basic

/-!
# Actual tensor coefficient reduction kills one original class and retains another

The genuine Z8-to-Z4 coefficient reduction induces its natural
transformation through native tensoringRight. It kills the original
nonzero tensor-one-four comparison homology class. The Z4 row itself
retains a different nonzero tensor-one-two class with no original lift.
Neither class behavior is an input or a claimed exact tensor theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatWideTensorReduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient MathlibExtTest.NonflatWideJoint
open MathlibExtTest.NonflatWideComparisonHomology

/-- The actual reduced coefficient carrier is the original integer module ZMod4. -/
abbrev reducedCoefficient := ModuleCat.of ℤ (ZMod 4)

/-- The reduced tensor functor is native tensoring on the right with the original ZMod4 module. -/
abbrev G : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorRight reducedCoefficient

/-- The genuine coefficient reduction uses the native ring reduction and integer-linear map. -/
def coefficientReduction : ModuleCat.of ℤ (ZMod 8) ⟶ reducedCoefficient :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)).toAddMonoidHom.toIntLinearMap

/-- Native tensoringRight gives the actual natural transformation of the original tensor
functors. -/
def reductionTransformation : F ⟶ G :=
  (MonoidalCategory.tensoringRight (ModuleCat.{0} ℤ)).map coefficientReduction

/-- The actual tensor natural component retains the original coefficient reduction. -/
theorem reductionTransformation_tmul (P : ModuleCat.{0} ℤ) (x : P) (y : ZMod 8) :
    reductionTransformation.app P (x ⊗ₜ[ℤ] y) = x ⊗ₜ[ℤ] coefficientReduction y := rfl

/-- The original nonzero four coefficient reduces to zero in the actual ZMod4 carrier. -/
theorem coefficientReduction_four_zero : coefficientReduction (4 : ZMod 8) = 0 := by
  decide

/-- Actual natural tensor reduction kills the retained original nonzero tensor-one-four point. -/
theorem reduction_original_tensor_zero : reductionTransformation.app Z w = 0 := by
  change (1 : ℤ) ⊗ₜ[ℤ] coefficientReduction (4 : ZMod 8) = 0
  rw [coefficientReduction_four_zero, TensorProduct.tmul_zero]

/-- Actual natural reduction is not monic on the original tensor source. -/
theorem reduction_original_component_not_mono : ¬ Mono (reductionTransformation.app Z) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (reductionTransformation.app Z)).mp h
  exact w_nonzero (hi (reduction_original_tensor_zero.trans (map_zero _).symm))

/-- The actual original target-kernel map induced by tensor reduction. -/
def reductionTargetKernelMap :
    kernel (Pi.lift (fun i => F.map (equations i))) ⟶
      kernel (Pi.lift (fun i => G.map (equations i))) :=
  kernel.map _ _ (reductionTransformation.app Z)
    (Pi.map (fun i => reductionTransformation.app (targets i)))
    (wideKernelComparisonRowTransformation F G equations kernels
      reductionTransformation).comm₂₃.symm

/-- The actual original target-kernel map retains its common-source natural component. -/
theorem reductionTargetKernelMap_ι :
    reductionTargetKernelMap ≫ kernel.ι (Pi.lift (fun i => G.map (equations i))) =
      kernel.ι (Pi.lift (fun i => F.map (equations i))) ≫ reductionTransformation.app Z := by
  rw [reductionTargetKernelMap, kernel.map, kernel.lift_ι]

/-- Actual reduction kills the retained original nonzero joint-kernel class. -/
theorem reductionTargetKernelMap_original_four_zero :
    reductionTargetKernelMap targetFour = 0 := by
  apply (ModuleCat.mono_iff_injective
    (kernel.ι (Pi.lift (fun i => G.map (equations i))))).mp inferInstance
  have h := congrArg (fun m => m targetFour) reductionTargetKernelMap_ι
  change kernel.ι _ (reductionTargetKernelMap targetFour) =
    reductionTransformation.app Z (kernel.ι _ targetFour) at h
  rw [targetFour_value, reduction_original_tensor_zero] at h
  exact h.trans (map_zero _).symm

/-- The actual natural row homology map kills the original genuine tensor-one-four class. -/
theorem reduction_original_homology_four_zero :
    ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F G equations kernels reductionTransformation)
      originalHomologyFour = 0 := by
  have h := congrArg (fun m => m targetFour)
    (wideKernelComparisonObstruction_transformation F G equations kernels
      reductionTransformation)
  change wideKernelComparisonObstruction G equations kernels
    (reductionTargetKernelMap targetFour) =
      ShortComplex.homologyMap
        (wideKernelComparisonRowTransformation F G equations kernels reductionTransformation)
        originalHomologyFour at h
  rw [reductionTargetKernelMap_original_four_zero, map_zero] at h
  exact h.symm

/-- The actual original natural row homology map is not monic, witnessed by the original class. -/
theorem reduction_original_homology_not_mono :
    ¬ Mono (ShortComplex.homologyMap
      (wideKernelComparisonRowTransformation F G equations kernels reductionTransformation)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  exact originalHomologyFour_nonzero
    (hi (reduction_original_homology_four_zero.trans (map_zero _).symm))

/-- The actual reduced tensor coefficient has its own original tensor-one-two point. -/
def reducedTensorTwo : G.obj Z := (1 : ℤ) ⊗ₜ[ℤ] (2 : ZMod 4)

/-- The actual reduced tensor-one-two point is genuinely nonzero in the original tensor carrier. -/
theorem reducedTensorTwo_nonzero : reducedTensorTwo ≠ 0 := by
  intro h
  have hc := congrArg (TensorProduct.lid ℤ (ZMod 4)).hom h
  change (TensorProduct.lid ℤ (ZMod 4)).hom ((1 : ℤ) ⊗ₜ[ℤ] (2 : ZMod 4)) =
    (TensorProduct.lid ℤ (ZMod 4)).hom 0 at hc
  have h' : (2 : ZMod 4) = 0 := by
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using hc
  exact (by decide : (2 : ZMod 4) ≠ 0) h'

/-- The original reduced tensor point satisfies every actual mapped heterogeneous equation. -/
theorem reducedTensorTwo_equations (i : Index) : G.map (equations i) reducedTensorTwo = 0 := by
  cases i with
  | inl j =>
    cases j
    · change G.map b reducedTensorTwo = 0
      rw [b, G.map_zsmul, G.map_id]
      change (2 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (2 : ZMod 4)) = 0
      rw [← TensorProduct.tmul_smul]
      have h : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
      rw [h, TensorProduct.tmul_zero]
    · change G.map (0 : Z ⟶ T) reducedTensorTwo = 0
      rw [G.map_zero]
      rfl
  | inr j =>
    change G.map (0 : Z ⟶ Z) reducedTensorTwo = 0
    rw [G.map_zero]
    rfl

/-- The actual reduced tensor point defines its original free-source morphism. -/
def reducedTensorTwoHom : Z ⟶ G.obj Z :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (G.obj Z) reducedTensorTwo)

/-- Original reduced equations earn the actual native target-kernel lift. -/
def reducedTargetTwoHom : Z ⟶ kernel (Pi.lift (fun i => G.map (equations i))) :=
  kernel.lift _ reducedTensorTwoHom
    (by
      apply (comp_familyProduct_zero_iff (fun i => G.map (equations i)) _).mpr
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (G.map (equations i)).hom (z • reducedTensorTwo) = 0
      rw [map_smul, reducedTensorTwo_equations, smul_zero])

/-- The actual native kernel-lift inclusion retains the original reduced tensor morphism. -/
theorem reducedTargetTwoHom_ι :
    reducedTargetTwoHom ≫ kernel.ι (Pi.lift (fun i => G.map (equations i))) =
      reducedTensorTwoHom := kernel.lift_ι _ _ _

/-- The original integer unit gives an actual target-kernel point for the reduced tensor functor. -/
def reducedTargetTwo : kernel (Pi.lift (fun i => G.map (equations i))) :=
  reducedTargetTwoHom (1 : ℤ)

/-- The actual native target-kernel inclusion retains the original reduced tensor-one-two point. -/
theorem reducedTargetTwo_value :
    kernel.ι (Pi.lift (fun i => G.map (equations i))) reducedTargetTwo = reducedTensorTwo := by
  have h := congrArg (fun m => m (1 : ℤ)) reducedTargetTwoHom_ι
  change kernel.ι _ reducedTargetTwo = (1 : ℤ) • reducedTensorTwo at h
  simpa only [one_smul] using h

/-- The actual reduced target-kernel point is nonzero before taking the comparison quotient. -/
theorem reducedTargetTwo_nonzero : reducedTargetTwo ≠ 0 := by
  intro h
  exact reducedTensorTwo_nonzero (reducedTargetTwo_value.symm.trans (by rw [h]; exact map_zero _))

/-- Zero-preserving tensor reduction retains the actual original source-wide zero object. -/
theorem reducedMappedOriginalWide_isZero : IsZero (G.obj (wideJointKernel equations kernels)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h : 𝟙 (wideJointKernel equations kernels) = 0 := originalWide_isZero.eq_of_src _ _
  simpa only [G.map_id, G.map_zero] using congrArg (fun m => G.map m) h

/-- The actual reduced target two-point has no lift from the original mapped source-wide object. -/
theorem reducedTargetTwo_has_no_original_lift :
    ¬ ∃ x : G.obj (wideJointKernel equations kernels),
      wideJointKernelComparison G equations kernels x = reducedTargetTwo := by
  rintro ⟨x, hx⟩
  have h : wideJointKernelComparison G equations kernels = 0 :=
    reducedMappedOriginalWide_isZero.eq_of_src _ _
  rw [h] at hx
  change (0 : kernel (Pi.lift (fun i => G.map (equations i)))) = reducedTargetTwo at hx
  exact reducedTargetTwo_nonzero hx.symm

/-- The actual reduced tensor row has its own original native homology two-class. -/
def reducedHomologyTwo : (wideKernelComparisonRow G equations kernels).homology :=
  wideKernelComparisonObstruction G equations kernels reducedTargetTwo

/-- The actual reduced tensor row retains a genuine nonzero original two-class. -/
theorem reducedHomologyTwo_nonzero : reducedHomologyTwo ≠ 0 :=
  wideKernelComparisonObstruction_nonzero_of_no_original_lift G equations kernels
    reducedTargetTwo reducedTargetTwo_has_no_original_lift

/-- Actual natural reduction kills the old class while the reduced row retains a different class. -/
theorem actual_natural_reduction_nonflat_class_controls :
    originalHomologyFour ≠ 0 ∧
      ShortComplex.homologyMap
        (wideKernelComparisonRowTransformation F G equations kernels reductionTransformation)
        originalHomologyFour = 0 ∧ reducedHomologyTwo ≠ 0 :=
  ⟨originalHomologyFour_nonzero, reduction_original_homology_four_zero,
    reducedHomologyTwo_nonzero⟩

end MathlibExtTest.NonflatWideTensorReduction
