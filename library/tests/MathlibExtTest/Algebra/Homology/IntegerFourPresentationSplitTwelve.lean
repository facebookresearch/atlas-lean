/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationCorrectionLiftFibers
public import MathlibExtTest.Algebra.Homology.IntegerFourPresentationLiftObstruction

/-!
# A nonzero restriction with zero complete obstruction

The same integer presentation of `ZMod 4` behaves differently for reduction
from `ZMod 12`. Multiplication by nine gives a section. The stage restriction
still sends the integer generator to four, but this restriction is a correction
image, so its complete cokernel class is zero. Adding the stage and quotient
lift instead of subtracting them fails to give a kernel-valued correction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegerFourPresentation

open CategoryTheory Limits ShortComplex

/-- Reduction from twelve to four is the second target map for the same presentation. -/
def twelveToFour : ModuleCat.of ℤ (ZMod 12) ⟶ ModuleCat.of ℤ (ZMod 4) :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)).toAddMonoidHom.toIntLinearMap

/-- The second target reduction is epic by residue-ring surjectivity. -/
instance twelveToFour_epi : Epi twelveToFour :=
  (ModuleCat.epi_iff_surjective _).2
    (ZMod.ringHom_surjective (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)))

/-- The second integer stage lift sends the generator to one in `ZMod 12`. -/
def twelveStage : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 12) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 12)).toAddMonoidHom.toIntLinearMap

/-- The second stage lift has the same original integer quotient composite. -/
theorem twelveStage_comp : twelveStage ≫ twelveToFour = fourPresentation.g ≫ 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext n
  change (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)) (n : ZMod 12) = (n : ZMod 4)
  exact map_intCast _ _

/-- The multiplier nine defines an additive section on the four residue coordinates. -/
def twelveSectionAddHom : ZMod 4 →+ ZMod 12 where
  toFun x := 9 * (x.val : ZMod 12)
  map_zero' := by norm_num
  map_add' x y := by
    fin_cases x <;> fin_cases y <;> norm_num

/-- Integer linearization gives the section as a morphism of the original module category. -/
def twelveSection : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 12) :=
  ModuleCat.ofHom twelveSectionAddHom.toIntLinearMap

/-- The second target map has the displayed section with the original identity composite. -/
theorem twelveSection_comp : twelveSection ≫ twelveToFour = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x <;>
    norm_num [twelveSection, twelveSectionAddHom, twelveToFour,
      ZMod.castHom_apply, ZMod.cast_eq_val]

/-- The original restriction again reads four on the integer generator. -/
theorem twelveStage_restriction_generator :
    (fourPresentation.presentationKernelRestriction twelveToFour (𝟙 _) twelveStage
        twelveStage_comp ≫ kernel.ι twelveToFour) (1 : ℤ) = (4 : ZMod 12) := by
  rw [fourPresentation.presentationKernelRestriction_ι]
  change (((4 : ℤ) * 1 : ℤ) : ZMod 12) = 4
  norm_num

/-- The raw kernel restriction is nonzero even though a quotient lift exists. -/
theorem twelveStage_restriction_nonzero :
    fourPresentation.presentationKernelRestriction twelveToFour (𝟙 _) twelveStage
      twelveStage_comp ≠ 0 := by
  intro h
  have hz : (fourPresentation.presentationKernelRestriction twelveToFour (𝟙 _) twelveStage
      twelveStage_comp ≫ kernel.ι twelveToFour) (1 : ℤ) = 0 := by
    rw [h, zero_comp]
    rfl
  rw [twelveStage_restriction_generator] at hz
  norm_num at hz

/-- The complete obstruction is zero because the same target reduction has its section. -/
theorem twelveStage_obstruction_zero :
    fourPresentation.presentationObstructionClass twelveToFour (𝟙 _) twelveStage
      twelveStage_comp = 0 := by
  apply (fourPresentation.presentationObstructionClass_lift_iff twelveToFour
    fourPresentation_shortExact (𝟙 _) twelveStage twelveStage_comp).2
  exact ⟨twelveSection, twelveSection_comp⟩

/-- The correction attached to the section retains its original coordinate four. -/
theorem twelveSection_correction_generator :
    (fourPresentation.presentationCorrectionOfLift twelveToFour (𝟙 _) twelveStage
        twelveStage_comp twelveSection twelveSection_comp ≫ kernel.ι twelveToFour)
      (1 : ℤ) = (4 : ZMod 12) := by
  rw [fourPresentation.presentationCorrectionOfLift_ι]
  norm_num [twelveStage, twelveSection, twelveSectionAddHom, fourPresentation, fourQuotient]

/-- A plus sign in the correction formula gives a nonzero target coordinate. -/
theorem twelve_wrong_correction_not_kernel :
    twelveToFour (twelveStage (1 : ℤ) + twelveSection (fourQuotient (1 : ℤ))) ≠ 0 := by
  norm_num [twelveToFour, twelveStage, twelveSection, twelveSectionAddHom,
    fourQuotient, ZMod.castHom_apply, ZMod.cast_eq_val]

end MathlibExtTest.IntegerFourPresentation
