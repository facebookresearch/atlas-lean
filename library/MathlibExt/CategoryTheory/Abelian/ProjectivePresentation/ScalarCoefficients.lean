/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.IntegralTwoDefect
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.Additivity

/-!
# Actual scalar coefficient maps on presentation defects

An integer scalar natural endomorphism of an additive coefficient functor
acts by the same scalar on the native presentation defect. The original
kernel-inclusion characteristic proves this equality. The actual integral
two-residue defect then supplies a nonzero unit class retained by scalar
three and killed by scalar two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.ShortComplex.IntegralTensorComparison

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectivePresentation X) (F : C ⥤ D) [F.Additive]

/-- The actual scalar coefficient transformation acts by that scalar on the native defect. -/
lemma leftDefectCoefficientMap_scalar (r : ℤ) :
    leftDefectCoefficientMap P F F (r • 𝟙 F) =
      r • 𝟙 (kernel (F.map (kernel.ι P.f))) := by
  apply (cancel_mono (kernel.ι (F.map (kernel.ι P.f)))).mp
  rw [leftDefectCoefficientMap_inclusion]
  change kernel.ι (F.map (kernel.ι P.f)) ≫ (r • 𝟙 _) =
    (r • 𝟙 _) ≫ kernel.ι (F.map (kernel.ι P.f))
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

end CategoryTheory.ProjectivePresentation

namespace CategoryTheory.ProjectivePresentation.IntegralTwo

/-- The native coefficient defect chart reads scalar actions on the actual residue classes. -/
lemma integerTwoDefectClass_scalar_read (r : ℤ) (x : ZMod 2) :
    integerTwoDefectIso.hom
      (leftDefectCoefficientMap integerTwoPresentation tensorTwo tensorTwo
        (r • 𝟙 tensorTwo) (integerTwoDefectClass x)) = r • x := by
  rw [leftDefectCoefficientMap_scalar]
  change integerTwoDefectIso.hom (r • integerTwoDefectClass x) = r • x
  rw [integerTwoDefectIso.hom.hom.map_smul, integerTwoDefectClass_read]

/-- Scalar three retains the actual nonzero unit residue of the presentation defect. -/
lemma integerTwoDefect_three_unit_read :
    integerTwoDefectIso.hom
      (leftDefectCoefficientMap integerTwoPresentation tensorTwo tensorTwo
        ((3 : ℤ) • 𝟙 tensorTwo) (integerTwoDefectClass 1)) = 1 := by
  rw [integerTwoDefectClass_scalar_read, three_smul_residue]

/-- Scalar two kills the same actual nonzero unit residue. -/
lemma integerTwoDefect_two_unit_read :
    integerTwoDefectIso.hom
      (leftDefectCoefficientMap integerTwoPresentation tensorTwo tensorTwo
        ((2 : ℤ) • 𝟙 tensorTwo) (integerTwoDefectClass 1)) = 0 := by
  rw [integerTwoDefectClass_scalar_read, two_smul_residue]

end CategoryTheory.ProjectivePresentation.IntegralTwo
