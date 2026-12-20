/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationObstructionCoefficientTransport
public import MathlibExtTest.Algebra.Homology.IntegerFourPresentationLiftObstruction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tensoring kills a nonzero presentation obstruction

Right tensoring with `ZMod 2` sends the original multiplication-by-four
presentation inclusion to zero and retains a nonzero source generator. The
mapped presentation is therefore not short exact. Its stage restriction is
zero, so the coefficient map kills the nonzero obstruction for reduction from
eight to four. This exhibits both the lost hypothesis and the original class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegerFourPresentation

open CategoryTheory Limits ShortComplex

local notation "T₂" =>
  CategoryTheory.MonoidalCategory.tensorRight (ModuleCat.of ℤ (ZMod 2))

/-- The tensor of the two original generators is retained in the source module. -/
def fourTensorGenerator : ℤ ⊗[ℤ] ZMod 2 := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The integer tensor-unit chart detects the original tensor generator as nonzero. -/
theorem fourTensorGenerator_nonzero : fourTensorGenerator ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
  norm_num [fourTensorGenerator] at h'

/-- Every tensor coefficient is killed by the original integer multiplier four. -/
theorem four_smul_tensor_coefficient (a : ZMod 2) : (4 : ℤ) • a = 0 := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 2) (4 : ℤ) a]
  change (4 : ZMod 2) * a = 0
  norm_num

/-- The native right-tensor functor sends the original presentation inclusion to zero. -/
theorem fourInclusion_tensor_zero : T₂.map fourInclusion = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro n a
  change fourInclusion.hom.rTensor (ZMod 2) (n ⊗ₜ[ℤ] a) = 0
  rw [LinearMap.rTensor_tmul]
  change ((4 : ℤ) • n) ⊗ₜ[ℤ] a = 0
  rw [TensorProduct.smul_tmul, four_smul_tensor_coefficient, TensorProduct.tmul_zero]

/-- The mapped first arrow is not monic because it kills the same nonzero tensor generator. -/
theorem fourInclusion_tensor_not_mono : ¬ Mono (T₂.map fourInclusion) := by
  intro hm
  have hi := (ModuleCat.mono_iff_injective (T₂.map fourInclusion)).1 hm
  apply fourTensorGenerator_nonzero
  apply hi
  rw [fourInclusion_tensor_zero]
  rfl

/-- The original short-exact presentation loses its first-map condition after tensoring. -/
theorem fourPresentation_tensor_not_shortExact : ¬ (fourPresentation.map T₂).ShortExact := by
  intro h
  exact fourInclusion_tensor_not_mono h.mono_f

/-- The mapped stage lift retains the original target-map composite. -/
theorem eightStage_tensor_comp :
    T₂.map eightStage ≫ T₂.map eightToFour =
      (fourPresentation.map T₂).g ≫ T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4))) := by
  rw [← T₂.map_comp, eightStage_comp, T₂.map_comp]

/-- The mapped stage restriction is zero because the mapped presentation inclusion is zero. -/
theorem eightStage_tensor_restriction_zero :
    (fourPresentation.map T₂).presentationKernelRestriction (T₂.map eightToFour)
      (T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4)))) (T₂.map eightStage)
      eightStage_tensor_comp = 0 := by
  apply (cancel_mono (kernel.ι (T₂.map eightToFour))).1
  rw [(fourPresentation.map T₂).presentationKernelRestriction_ι, zero_comp]
  change T₂.map fourInclusion ≫ T₂.map eightStage = 0
  rw [fourInclusion_tensor_zero, zero_comp]

/-- The complete mapped obstruction class vanishes, without assuming the mapped presentation
exact. -/
theorem eightStage_tensor_obstruction_zero :
    (fourPresentation.map T₂).presentationObstructionClass (T₂.map eightToFour)
      (T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4)))) (T₂.map eightStage)
      eightStage_tensor_comp = 0 := by
  rw [presentationObstructionClass, eightStage_tensor_restriction_zero, map_zero]

/-- The coefficient map kills the original nonzero correction-cokernel class. -/
theorem eightStage_coefficient_obstruction_killed :
    presentationObstructionCoefficientMap T₂ fourPresentation eightToFour
      (fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
        eightStage_comp) = 0 := by
  rw [presentationObstructionCoefficientMap_class]
  exact eightStage_tensor_obstruction_zero

/-- Tensor loss retains both the nonzero original class and its zero coefficient image. -/
theorem eightStage_nonzero_class_zero_tensor_image :
    fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
        eightStage_comp ≠ 0 ∧
      presentationObstructionCoefficientMap T₂ fourPresentation eightToFour
        (fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
          eightStage_comp) = 0 :=
  ⟨eightStage_obstruction_nonzero, eightStage_coefficient_obstruction_killed⟩

end MathlibExtTest.IntegerFourPresentation
