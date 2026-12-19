/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeSplitSequenceUpperCoefficients
public import MathlibExtTest.Algebra.Homology.NativeIntegerCokernelSequenceTensorControl
public meta import Mathlib.Tactic.NormNum

/-!
# Original noncommuting upper coefficients and a nonflat split-row control

The two actual integer row endomorphisms preserve the native split
row but their middle coefficients do not commute. The native lower
shear cannot preserve this row with identity endpoints. Tensor-right
by ZMod two retains the original split row through its actual mapped
splitting, alongside the nonsplit cokernel row that loses monicity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NativeIntegerSplitUpperCoefficientControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

abbrev C := NativeIntegerCokernelSequenceTensorControl.C
abbrev Z : C := NativeIntegerCokernelSequenceTensorControl.Z
abbrev H : C ⥤ C := NativeIntegerCokernelSequenceTensorControl.H

/-- The original integer split row is the native inclusion and projection. -/
abbrev S : ShortComplex C := upperSplitRow Z Z

/-- The original first endpoint identity and zero last endpoint retain the off-diagonal identity. -/
def firstCoefficient : S ⟶ S := upperSplitRowMap Z Z (𝟙 Z) 0 (𝟙 Z)

/-- The original second coefficient retains the last endpoint and off-diagonal identity. -/
def secondCoefficient : S ⟶ S := upperSplitRowMap Z Z 0 (𝟙 Z) (𝟙 Z)

/-- The native original split row is short exact. -/
theorem original_shortExact : S.ShortExact := upperSplitRow_shortExact Z Z

/-- The original first-then-second middle word has zero off-diagonal entry. -/
theorem first_second_offDiagonal :
    biprod.inr ≫ (firstCoefficient.τ₂ ≫ secondCoefficient.τ₂) ≫ biprod.fst =
      0 := by
  simp [firstCoefficient, secondCoefficient, upperSplitRowMap, upperMiddleCoefficient,
    Biprod.ofComponents_comp, Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

/-- The original reversed middle word has twice the off-diagonal identity. -/
theorem second_first_offDiagonal :
    biprod.inr ≫ (secondCoefficient.τ₂ ≫ firstCoefficient.τ₂) ≫ biprod.fst = 𝟙 Z + 𝟙 Z := by
  simp [firstCoefficient, secondCoefficient, upperSplitRowMap, upperMiddleCoefficient,
    Biprod.ofComponents_comp, Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

/-- The two original split-row endomorphisms do not commute over the integers. -/
theorem original_coefficients_do_not_commute :
    firstCoefficient ≫ secondCoefficient ≠ secondCoefficient ≫ firstCoefficient := by
  intro h
  have hw := congrArg (fun a : S ⟶ S => biprod.inr ≫ a.τ₂ ≫ biprod.fst) h
  change biprod.inr ≫ (firstCoefficient.τ₂ ≫ secondCoefficient.τ₂) ≫ biprod.fst =
    biprod.inr ≫ (secondCoefficient.τ₂ ≫ firstCoefficient.τ₂) ≫ biprod.fst at hw
  rw [first_second_offDiagonal, second_first_offDiagonal] at hw
  have hx := congrArg (fun a : Z ⟶ Z => a.hom (1 : ℤ)) hw
  norm_num at hx

/-- The native opposite shear has an actual nonzero first-to-last entry. -/
def lowerMiddle : Z ⊞ Z ⟶ Z ⊞ Z :=
  (Biprod.unipotentUpper (𝟙 Z)).hom

/-- The original first-to-last entry of the native lower middle coefficient is the identity. -/
theorem lowerMiddle_first_to_last :
    biprod.inl ≫ lowerMiddle ≫ biprod.snd = 𝟙 Z := by
  simp [lowerMiddle, Biprod.unipotentUpper, Category.assoc]

/-- The native opposite shear cannot preserve the original split-row inclusion. -/
theorem lowerMiddle_cannot_preserve_original_inclusion :
    ¬ (𝟙 Z ≫ S.f = S.f ≫ lowerMiddle) := by
  intro h
  have hw := congrArg (fun a : Z ⟶ Z ⊞ Z => a ≫ biprod.snd) h
  change (𝟙 Z ≫ biprod.inl) ≫ biprod.snd =
    (biprod.inl ≫ lowerMiddle) ≫ biprod.snd at hw
  simp only [Category.assoc, Category.id_comp, biprod.inl_snd] at hw
  change (0 : Z ⟶ Z) = biprod.inl ≫ lowerMiddle ≫ biprod.snd at hw
  rw [lowerMiddle_first_to_last] at hw
  have hx := congrArg (fun a : Z ⟶ Z => a.hom (1 : ℤ)) hw
  norm_num at hx

/-- The nonflat tensor coefficient retains this original split row by its actual
mapped splitting. -/
def tensor_original_splitting : (S.map H).Splitting :=
  (upperSplitRowSplitting Z Z).map H

/-- Actual tensor mapping retains the original split short exact row without a flatness premise. -/
theorem tensor_original_shortExact : (S.map H).ShortExact :=
  tensor_original_splitting.shortExact

/-- The original nonsplit integer cokernel row loses short exactness under the same coefficient. -/
theorem same_coefficient_nonsplit_row_failure :
    ¬ (NativeIntegerCokernelSequenceTensorControl.originalSequence.map H).ShortExact :=
  NativeIntegerCokernelSequenceTensorControl.tensor_originalSequence_not_shortExact

/-- The retained mapped splitting has the actual tensor image of the native first projection. -/
theorem tensor_original_retraction : tensor_original_splitting.r = H.map biprod.fst := rfl

/-- The retained mapped splitting has the actual tensor image of the native last inclusion. -/
theorem tensor_original_section : tensor_original_splitting.s = H.map biprod.inr := rfl

end NativeIntegerSplitUpperCoefficientControls
