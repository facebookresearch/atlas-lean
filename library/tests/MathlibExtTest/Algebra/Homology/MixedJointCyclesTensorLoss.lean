/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.MixedJointCyclesModFour
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Loss of joint-cycle comparison under tensoring

Tensor the ZMod 4 mixed complex with ZMod 2 over the integers. The doubled
mixed operator becomes zero, so every degree-zero tensor is jointly closed.
The tensor image of the original joint-cycle inclusion is zero. A nonzero
joint cycle therefore lies outside the image of the coefficient comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MixedComplex MixedJointCyclesModFour
open CategoryTheory.MonoidalCategory

namespace MixedJointCyclesTensorLoss

/-- The nonzero coefficient module ZMod 2 over the integers. -/
abbrev T : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- Tensoring on the right by ZMod 2. -/
abbrev F : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorRight T

/-- The mixed complex obtained by tensoring the concrete ZMod 4 example. -/
def image : MixedComplex (ModuleCat ℤ) := F.mapMixedComplex.obj mixed

/-- Reduction from ZMod 4 to ZMod 2 as an integer-linear map. -/
def reduction : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- The tensor functional detecting the class of one tensored with one. -/
def tensorDetection : V ⊗ T ⟶ T :=
  ModuleCat.tensorLift (fun x y => reduction x * y)
    (by intro x x' y; rw [map_add, add_mul])
    (by intro r x y; rw [map_smul, smul_mul_assoc])
    (by intro x y y'; rw [mul_add])
    (by intro r x y; rw [mul_smul_comm])

open scoped TensorProduct

/-- One tensored with one is nonzero. -/
lemma one_tmul_one_ne_zero :
    ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2)) ≠ 0 := by
  intro h
  have hd := congrArg tensorDetection h
  change reduction (1 : ZMod 4) * (1 : ZMod 2) = 0 at hd
  norm_num [reduction] at hd

/-- Twice any ZMod 2 coefficient is zero. -/
lemma two_smul_coefficient (t : ZMod 2) : (2 : ℤ) • t = 0 := by
  exact (show ∀ t : ZMod 2, (2 : ℤ) • t = 0 by decide) t

/-- Two in ZMod 4 tensors to zero against every coefficient. -/
lemma two_tmul (t : ZMod 2) :
    (2 : ZMod 4) ⊗ₜ[ℤ] t = 0 := by
  have h : (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by decide
  rw [h, TensorProduct.smul_tmul, two_smul_coefficient, TensorProduct.tmul_zero]

/-- Doubling becomes zero after tensoring. -/
lemma tensor_twice_zero : F.map twice = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z t =>
      change twice z ⊗ₜ[ℤ] t = 0
      have hz : twice z = (2 : ℤ) • z :=
        (show ∀ z : ZMod 4, twice z = (2 : ℤ) • z by decide) z
      rw [hz, TensorProduct.smul_tmul, two_smul_coefficient,
        TensorProduct.tmul_zero]
  | add x y hx hy =>
      change (F.map twice) (x + y) = 0
      rw [map_add, hx, hy, add_zero]

/-- The degree-zero mixed operator in the coefficient complex is zero. -/
lemma image_B_zero : image.B 0 = 0 := by
  change F.map (mixed.B 0) = 0
  rw [mixed_B_zero, tensor_twice_zero]

/-- Jointly closed values in the original degree-zero module are zero or two. -/
lemma original_joint_value (z : jointCycles mixed 0) :
    kernel.ι (jointCyclesArrow mixed 0) z = 0 ∨
      kernel.ι (jointCyclesArrow mixed 0) z = (2 : ZMod 4) := by
  have h := congrArg (fun f => f z) (jointCycles_ι_B mixed 0)
  change twice (kernel.ι (jointCyclesArrow mixed 0) z) = 0 at h
  exact (show ∀ x : ZMod 4, twice x = 0 → x = 0 ∨ x = 2 by decide) _ h

/-- Tensoring annihilates the original joint-cycle inclusion. -/
lemma tensor_joint_inclusion_zero :
    F.map (kernel.ι (jointCyclesArrow mixed 0)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z t =>
      change kernel.ι (jointCyclesArrow mixed 0) z ⊗ₜ[ℤ] t = 0
      rcases original_joint_value z with hz | hz
      · rw [hz, TensorProduct.zero_tmul]
      · rw [hz]
        exact two_tmul t
  | add x y hx hy =>
      change (F.map (kernel.ι (jointCyclesArrow mixed 0))) (x + y) = 0
      rw [map_add, hx, hy, add_zero]

/-- Both degree-zero operators vanish in the coefficient mixed complex. -/
lemma image_joint_arrow_zero : jointCyclesArrow image 0 = 0 := by
  apply prod.hom_ext
  · simp only [jointCyclesArrow, prod.lift_fst, jointCycles_degreeZero_d, zero_comp]
  · simp only [jointCyclesArrow, prod.lift_snd, image_B_zero, zero_comp]

/-- The tensor of the two unit elements lifts to a joint cycle in the coefficient complex. -/
def imageJointOne : jointCycles image 0 :=
  (kernel.lift (jointCyclesArrow image 0) (𝟙 _) (by
    rw [image_joint_arrow_zero, comp_zero]))
      ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2))

/-- The chosen target joint cycle retains the nonzero pure tensor. -/
lemma imageJointOne_value :
    kernel.ι (jointCyclesArrow image 0) imageJointOne =
      (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2) := by
  have h := congrArg
    (fun f => f ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2)))
    (kernel.lift_ι (jointCyclesArrow image 0) (𝟙 _) (by
      rw [image_joint_arrow_zero, comp_zero]))
  exact h

/-- The target joint-cycle object has a nonzero element. -/
lemma imageJointOne_ne_zero : imageJointOne ≠ 0 := by
  intro h
  have hv := imageJointOne_value
  rw [h, map_zero] at hv
  exact one_tmul_one_ne_zero hv.symm

/-- The canonical joint-cycle coefficient comparison is zero. -/
lemma joint_comparison_zero : jointCyclesCoefficientComparison F mixed 0 = 0 := by
  apply (cancel_mono (kernel.ι (jointCyclesArrow image 0))).1
  rw [jointCyclesCoefficientComparison_ι, tensor_joint_inclusion_zero, zero_comp]

/-- The nonzero target joint cycle has no preimage under coefficient comparison. -/
lemma imageJointOne_not_in_comparison :
    ¬ ∃ x : F.obj (jointCycles mixed 0),
      jointCyclesCoefficientComparison F mixed 0 x = imageJointOne := by
  rintro ⟨x, hx⟩
  rw [joint_comparison_zero] at hx
  change 0 = imageJointOne at hx
  exact imageJointOne_ne_zero hx.symm

/-- The joint-cycle coefficient comparison fails to be an epimorphism. -/
lemma joint_comparison_not_epi : ¬ Epi (jointCyclesCoefficientComparison F mixed 0) := by
  intro h
  have hs := (ModuleCat.epi_iff_surjective _).mp h
  exact imageJointOne_not_in_comparison (hs imageJointOne)

/-- The canonical coefficient comparison is not an isomorphism. -/
lemma joint_comparison_not_isIso :
    ¬ IsIso (jointCyclesCoefficientComparison F mixed 0) := by
  intro h
  letI := h
  exact joint_comparison_not_epi inferInstance

end MixedJointCyclesTensorLoss
