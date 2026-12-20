/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationObstruction
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A nonzero presentation obstruction for reduction from eight to four

The integer presentation of `ZMod 4` is short exact and has a projective middle
object. Reduction from `ZMod 8` to `ZMod 4` is epic, so the original cokernel
obstruction is zero. Nevertheless the identity of `ZMod 4` does not lift. Its
stage restriction sends the integer generator to four in `ZMod 8`, and its
complete correction-cokernel class is nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegerFourPresentation

open CategoryTheory Limits ShortComplex

/-- The original presentation inclusion multiplies the integer generator by four. -/
def fourInclusion : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- The original integer quotient map is the canonical cast into `ZMod 4`. -/
def fourQuotient : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 4) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 4)).toAddMonoidHom.toIntLinearMap

/-- Multiplication by four and the canonical quotient give the actual test presentation. -/
def fourPresentation : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk fourInclusion fourQuotient (by
    apply ModuleCat.hom_ext
    ext n
    change (((4 : ℤ) * n : ℤ) : ZMod 4) = 0
    norm_num)

/-- The original first map is injective over the integers. -/
theorem fourInclusion_injective : Function.Injective fourInclusion := by
  intro m n h
  change (4 : ℤ) * m = 4 * n at h
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h

/-- The original quotient map is surjective by native integer casting into a residue ring. -/
theorem fourQuotient_surjective : Function.Surjective fourQuotient :=
  ZMod.ringHom_surjective (Int.castRingHom (ZMod 4))

/-- Native integer divisibility identifies the exact kernel of the original quotient. -/
theorem fourPresentation_function_exact : Function.Exact fourInclusion fourQuotient := by
  intro n
  change (n : ZMod 4) = 0 ↔ ∃ m : ℤ, (4 : ℤ) * m = n
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, hm.symm⟩

/-- The test presentation is short exact, with its original maps. -/
theorem fourPresentation_shortExact : fourPresentation.ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    fourPresentation_function_exact
  mono_f := (ModuleCat.mono_iff_injective _).2 fourInclusion_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 fourQuotient_surjective

/-- The middle integer test object is projective by the native free-module instance. -/
instance fourPresentation_middle_projective : Projective fourPresentation.X₂ := by
  change Projective (ModuleCat.of ℤ ℤ)
  infer_instance

/-- Reduction from eight to four is the original target map. -/
def eightToFour : ModuleCat.of ℤ (ZMod 8) ⟶ ModuleCat.of ℤ (ZMod 4) :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)).toAddMonoidHom.toIntLinearMap

/-- The target reduction is epic by the native residue-ring surjectivity theorem. -/
instance eightToFour_epi : Epi eightToFour :=
  (ModuleCat.epi_iff_surjective _).2
    (ZMod.ringHom_surjective (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)))

/-- The integer stage lift sends the original generator to one in `ZMod 8`. -/
def eightStage : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 8) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 8)).toAddMonoidHom.toIntLinearMap

/-- The stage lift has exactly the original integer quotient composite. -/
theorem eightStage_comp : eightStage ≫ eightToFour = fourPresentation.g ≫ 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext n
  change (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) (n : ZMod 8) = (n : ZMod 4)
  exact map_intCast _ _

/-- Every target-kernel coordinate is killed by multiplication by four. -/
theorem eightToFour_kernel_four_smul (a : ZMod 8) (ha : eightToFour a = 0) :
    (4 : ℤ) • a = 0 := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 8) (4 : ℤ) a]
  change (4 : ZMod 8) * a = 0
  fin_cases a <;>
    norm_num [eightToFour, ZMod.castHom_apply, ZMod.cast_eq_val] at *

/-- No four-torsion coordinate in the source reduces to the target generator. -/
theorem eightToFour_four_torsion_not_one (a : ZMod 8) (ha : (4 : ℤ) • a = 0) :
    eightToFour a ≠ 1 := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 8) (4 : ℤ) a] at ha
  change (4 : ZMod 8) * a = 0 at ha
  fin_cases a <;>
    norm_num [eightToFour, ZMod.castHom_apply, ZMod.cast_eq_val] at *

/-- The epic target reduction has no section as a map of integer modules. -/
theorem eightToFour_no_section :
    ¬ ∃ q : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 8), q ≫ eightToFour = 𝟙 _ := by
  rintro ⟨q, hq⟩
  have hzero : (4 : ℤ) • (1 : ZMod 4) = 0 := by norm_num
  have ht : (4 : ℤ) • q (1 : ZMod 4) = 0 := by
    rw [← q.hom.map_smul, hzero, map_zero]
  have hq1 := congrArg (fun f => f (1 : ZMod 4)) hq
  exact eightToFour_four_torsion_not_one (q 1) ht hq1

/-- The actual quotient test object is not projective, as detected by the same epic reduction. -/
theorem fourQuotient_nonprojective : ¬ Projective (ModuleCat.of ℤ (ZMod 4)) := by
  intro hp
  letI : Projective (ModuleCat.of ℤ (ZMod 4)) := hp
  exact eightToFour_no_section ⟨Projective.factorThru (𝟙 _) eightToFour,
    Projective.factorThru_comp (𝟙 _) eightToFour⟩

/-- The original stage restriction reads four on the actual integer generator. -/
theorem eightStage_restriction_generator :
    (fourPresentation.presentationKernelRestriction eightToFour (𝟙 _) eightStage
        eightStage_comp ≫ kernel.ι eightToFour) (1 : ℤ) = (4 : ZMod 8) := by
  rw [fourPresentation.presentationKernelRestriction_ι]
  change (((4 : ℤ) * 1 : ℤ) : ZMod 8) = 4
  norm_num

/-- The complete correction-cokernel class of the actual stage lift is nonzero. -/
theorem eightStage_obstruction_nonzero :
    fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
      eightStage_comp ≠ 0 := by
  intro h
  apply eightToFour_no_section
  exact (fourPresentation.presentationObstructionClass_lift_iff eightToFour
    fourPresentation_shortExact (𝟙 _) eightStage eightStage_comp).1 h

/-- The original cokernel obstruction vanishes because the same target map is epic. -/
theorem eightToFour_cokernel_projection_zero : cokernel.π eightToFour = 0 := by
  apply (cancel_epi eightToFour).1
  rw [cokernel.condition, comp_zero]

/-- The projective-presentation obstruction is nonzero even with zero original cokernel
obstruction. -/
theorem eightToFour_projective_obstruction_nonzero :
    fourPresentation.projectivePresentationObstruction eightToFour (𝟙 _)
        (by rw [eightToFour_cokernel_projection_zero, comp_zero]) ≠ 0 := by
  rw [fourPresentation.projectivePresentationObstruction_eq_class eightToFour (𝟙 _)
    (by rw [eightToFour_cokernel_projection_zero, comp_zero]) eightStage eightStage_comp]
  exact eightStage_obstruction_nonzero

end MathlibExtTest.IntegerFourPresentation
