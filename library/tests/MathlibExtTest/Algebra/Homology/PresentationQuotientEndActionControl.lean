/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationEndAction
public import MathlibExt.Algebra.Homology.PresentationQuotientElementLaws
public import MathlibExtTest.Algebra.Homology.IntegerFourPresentationLiftObstruction

/-!
# A nonzero quotient endomorphism kills a nonzero correction class

The original `ZMod 4` test object is not projective, but its projective
presentation gives the canonical opposite-endomorphism action. Multiplication
by two on the quotient is nonzero and lifts through reduction from eight to
four. It therefore kills the original nonzero identity obstruction. The unit
operator retains that same class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.PresentationEndControl

open CategoryTheory Limits ShortComplex Opposite
open MathlibExtTest.IntegerFourPresentation

/-- The original short-exact integer presentation is an object of the quotient category. -/
def fourPresentationObject : ProjectiveQuotientPresentationCategory (ModuleCat ℤ) :=
  { sequence := fourPresentation
    shortExact := fourPresentation_shortExact
    middleProjective := inferInstance }

/-- The nonzero quotient multiplier gives the opposite-category endomorphism operator. -/
def quotientDouble : End (op fourPresentationObject) :=
  End.of ((InducedCategory.homMk ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 4)))).op)

/-- Multiplication by two is nonzero on the original quotient generator. -/
theorem quotientDouble_nonzero : quotientDouble ≠ 0 := by
  intro h
  have hn := congrArg (fun f : End (op fourPresentationObject) =>
    f.asHom.unop.hom.hom (1 : ZMod 4)) h
  change (2 : ZMod 4) = 0 at hn
  norm_num at hn

/-- The actual quotient multiplier has an additive lift to `ZMod 8`. -/
def quotientDoubleLiftAddHom : ZMod 4 →+ ZMod 8 where
  toFun x := 2 * (x.val : ZMod 8)
  map_zero' := by norm_num
  map_add' x y := by
    fin_cases x <;> fin_cases y <;> norm_num

/-- Integer linearization retains the same original multiplier lift. -/
def quotientDoubleLift : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 8) :=
  ModuleCat.ofHom quotientDoubleLiftAddHom.toIntLinearMap

/-- The multiplier lift has its original reduction composite. -/
theorem quotientDoubleLift_comp :
    quotientDoubleLift ≫ eightToFour = (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 4)) := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x <;> norm_num [quotientDoubleLift, quotientDoubleLiftAddHom, eightToFour,
    ZMod.castHom_apply, ZMod.cast_eq_val]

/-- The canonical quotient-double operator kills the original nonzero identity obstruction. -/
theorem quotientDouble_kills_identity_obstruction :
    presentationCorrectionEndAction eightToFour fourPresentationObject quotientDouble
      (fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
        eightStage_comp) = 0 := by
  let q := (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 4))
  let s := fourPresentation.projectivePresentationMapLift fourPresentation
    fourPresentation_shortExact q
  have hs : (s.τ₂ ≫ eightStage) ≫ eightToFour = fourPresentation.g ≫ (q ≫ 𝟙 _) := by
    rw [Category.assoc, eightStage_comp, ← Category.assoc, s.comm₂₃,
      projectivePresentationMapLift_τ₃, Category.assoc]
  have hz : fourPresentation.presentationObstructionClass eightToFour (q ≫ 𝟙 _)
      (s.τ₂ ≫ eightStage) hs = 0 := by
    apply (fourPresentation.presentationObstructionClass_lift_iff eightToFour
      fourPresentation_shortExact (q ≫ 𝟙 _) (s.τ₂ ≫ eightStage) hs).2
    exact ⟨quotientDoubleLift, by simpa only [Category.comp_id] using quotientDoubleLift_comp⟩
  change projectivePresentationQuotientPullback eightToFour fourPresentation_shortExact q
      (fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
        eightStage_comp) = 0
  rw [projectivePresentationQuotientPullback_class]
  exact hz

/-- The same representation retains the original nonzero class under its identity operator. -/
theorem quotientUnit_retains_identity_obstruction :
    presentationCorrectionEndAction eightToFour fourPresentationObject 1
      (fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
        eightStage_comp) =
      fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
        eightStage_comp :=
  presentationCorrectionEndAction_one _ _ _

/-- Nonzero quotient data and nonzero obstruction data coexist with the computed action loss. -/
theorem quotientEndAction_nonzero_and_loss :
    quotientDouble ≠ 0 ∧
      fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
        eightStage_comp ≠ 0 ∧
      presentationCorrectionEndAction eightToFour fourPresentationObject quotientDouble
        (fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
          eightStage_comp) = 0 :=
  ⟨quotientDouble_nonzero, eightStage_obstruction_nonzero,
    quotientDouble_kills_identity_obstruction⟩

end MathlibExtTest.PresentationEndControl
