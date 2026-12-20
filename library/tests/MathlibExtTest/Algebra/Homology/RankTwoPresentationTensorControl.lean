/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.RankTwoProjectivePresentationComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Nonflat coefficients distinguish the two presentation coordinates

The rank-two integer presentation has first-map multipliers four and one.
Right tensoring with `ZMod 2` kills the first tensor generator and preserves
the second. Separate tensor-unit functionals detect both generators as nonzero.
Thus the mapped presentation cannot be an object of the short-exact
projective-presentation category, even though its second coordinate survives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.RankTwoPresentation

open CategoryTheory Limits ShortComplex

local notation "T₂" =>
  CategoryTheory.MonoidalCategory.tensorRight (ModuleCat.of ℤ (ZMod 2))

/-- The original first integer coordinate gives the first pure tensor. -/
def pairFirstTensor : (ℤ × ℤ) ⊗[ℤ] ZMod 2 := (1, 0) ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The original second integer coordinate gives the other pure tensor. -/
def pairSecondTensor : (ℤ × ℤ) ⊗[ℤ] ZMod 2 := (0, 1) ⊗ₜ[ℤ] (1 : ZMod 2)

/-- First-coordinate tensor mapping followed by the tensor unit gives its residue functional. -/
def pairFirstTensorReadout : (ℤ × ℤ) ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.lid ℤ (ZMod 2)).toLinearMap.comp
    ((LinearMap.fst ℤ ℤ ℤ).rTensor (ZMod 2))

/-- Second-coordinate tensor mapping gives the independent residue functional. -/
def pairSecondTensorReadout : (ℤ × ℤ) ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.lid ℤ (ZMod 2)).toLinearMap.comp
    ((LinearMap.snd ℤ ℤ ℤ).rTensor (ZMod 2))

/-- The two readouts distinguish the original first tensor coordinate. -/
theorem pairFirstTensor_readouts :
    pairFirstTensorReadout pairFirstTensor = 1 ∧
      pairSecondTensorReadout pairFirstTensor = 0 := by
  constructor <;> simp [pairFirstTensorReadout, pairSecondTensorReadout, pairFirstTensor]

/-- The two readouts distinguish the original second tensor coordinate. -/
theorem pairSecondTensor_readouts :
    pairFirstTensorReadout pairSecondTensor = 0 ∧
      pairSecondTensorReadout pairSecondTensor = 1 := by
  constructor <;> simp [pairFirstTensorReadout, pairSecondTensorReadout, pairSecondTensor]

/-- Both original coordinate tensors are nonzero. -/
theorem pairCoordinateTensors_nonzero : pairFirstTensor ≠ 0 ∧ pairSecondTensor ≠ 0 := by
  constructor
  · intro h
    have hn := pairFirstTensor_readouts.1
    rw [h, map_zero] at hn
    norm_num at hn
  · intro h
    have hn := pairSecondTensor_readouts.2
    rw [h, map_zero] at hn
    norm_num at hn

/-- The coefficient functor kills the first original presentation coordinate. -/
theorem pairInclusion_tensor_first : (T₂.map pairInclusion) pairFirstTensor = 0 := by
  change pairInclusion.hom.rTensor (ZMod 2) pairFirstTensor = 0
  rw [pairFirstTensor, LinearMap.rTensor_tmul]
  change ((4 : ℤ) • (1, 0 : ℤ × ℤ)) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  rw [TensorProduct.smul_tmul]
  norm_num [smul_eq_mul]

/-- The same coefficient functor retains the second original presentation coordinate. -/
theorem pairInclusion_tensor_second :
    (T₂.map pairInclusion) pairSecondTensor = pairSecondTensor := by
  change pairInclusion.hom.rTensor (ZMod 2) pairSecondTensor = pairSecondTensor
  rw [pairSecondTensor, LinearMap.rTensor_tmul]
  rfl

/-- The mapped first arrow is not monic because it kills the detected first tensor. -/
theorem pairInclusion_tensor_not_mono : ¬ Mono (T₂.map pairInclusion) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (T₂.map pairInclusion)).1 h
  apply pairCoordinateTensors_nonzero.1
  apply hi
  rw [pairInclusion_tensor_first, map_zero]

/-- The mapped presentation loses the short-exact condition needed by its quotient category. -/
theorem pairPresentation_tensor_not_shortExact : ¬ (pairPresentation.map T₂).ShortExact := by
  intro h
  exact pairInclusion_tensor_not_mono h.mono_f

/-- Coordinate survival and loss occur simultaneously for the original nonflat example. -/
theorem pairPresentation_tensor_survival_and_loss :
    pairFirstTensor ≠ 0 ∧ pairSecondTensor ≠ 0 ∧
      (T₂.map pairInclusion) pairFirstTensor = 0 ∧
      (T₂.map pairInclusion) pairSecondTensor = pairSecondTensor ∧
      ¬ (pairPresentation.map T₂).ShortExact :=
  ⟨pairCoordinateTensors_nonzero.1, pairCoordinateTensors_nonzero.2,
    pairInclusion_tensor_first, pairInclusion_tensor_second,
    pairPresentation_tensor_not_shortExact⟩

end MathlibExtTest.RankTwoPresentation
