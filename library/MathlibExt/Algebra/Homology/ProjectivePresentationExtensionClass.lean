/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationObstructionRowMaps
public import MathlibExt.Algebra.Homology.PresentationQuotientElementLaws

/-!
# Projective-presentation classes detect extension splittings

An epic target onto the quotient test object has zero original cokernel
obstruction. Its complete presentation class is therefore defined without
choosing a stage lift as input. The class vanishes exactly when the target
admits a section and is natural under maps of extensions fixing the quotient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) [Projective S.X₂] {U : D} (B : U ⟶ S.X₃) [Epi B]

/-- The original extension quotient has zero cokernel projection. -/
theorem presentationExtension_cokernelProjection_zero : cokernel.π B = 0 := by
  apply (cancel_epi B).1
  rw [cokernel.condition, comp_zero]

/-- The complete class of an extension is the obstruction of the original quotient identity. -/
def presentationExtensionClass : cokernel (S.presentationCorrectionMap B) :=
  S.projectivePresentationObstruction B (𝟙 S.X₃)
    (by rw [S.presentationExtension_cokernelProjection_zero B, comp_zero])

/-- Every original lift of the presentation quotient computes the same extension class. -/
theorem presentationExtensionClass_eq_stage (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g) :
    S.presentationExtensionClass B = S.presentationObstructionClass B (𝟙 _) z
      (by simpa only [Category.comp_id] using hz) :=
  S.projectivePresentationObstruction_eq_class B (𝟙 _)
    (by rw [S.presentationExtension_cokernelProjection_zero B, comp_zero]) z
      (by simpa only [Category.comp_id] using hz)

/-- Zero extension class is equivalent to an actual section of the original quotient map. -/
theorem presentationExtensionClass_zero_iff_section (hS : S.ShortExact) :
    S.presentationExtensionClass B = 0 ↔ ∃ s : S.X₃ ⟶ U, s ≫ B = 𝟙 S.X₃ :=
  S.projectivePresentationObstruction_eq_zero_iff B hS (𝟙 _)
    (by rw [S.presentationExtension_cokernelProjection_zero B, comp_zero])

/-- A nonzero extension class rules out all original quotient sections. -/
theorem presentationExtensionClass_nonzero_iff_no_section (hS : S.ShortExact) :
    S.presentationExtensionClass B ≠ 0 ↔ ¬ ∃ s : S.X₃ ⟶ U, s ≫ B = 𝟙 S.X₃ :=
  not_congr (S.presentationExtensionClass_zero_iff_section B hS)

variable {U' : D} (B' : U' ⟶ S.X₃) [Epi B']

/-- Extension maps fixing the quotient transport the original complete extension class. -/
theorem presentationExtensionClass_naturality (f : U ⟶ U') (hf : B = f ≫ B') :
    S.presentationObstructionPushforward B B' f (𝟙 _) (by simpa using hf)
      (S.presentationExtensionClass B) = S.presentationExtensionClass B' := by
  have hy : 𝟙 S.X₃ ≫ cokernel.π B = 0 := by
    rw [S.presentationExtension_cokernelProjection_zero B, comp_zero]
  have h := S.projectivePresentationObstruction_naturality B B' f (𝟙 _)
    (by simpa using hf) ⟨𝟙 S.X₃, hy⟩
  simpa only [presentationExtensionClass, presentationLiftDomainMap_val,
    Category.comp_id] using h

/-- A splitting of the original extension yields zero class in every target extension map. -/
theorem presentationExtensionClass_target_zero (hS : S.ShortExact)
    (f : U ⟶ U') (hf : B = f ≫ B') (s : S.X₃ ⟶ U) (hs : s ≫ B = 𝟙 S.X₃) :
    S.presentationExtensionClass B' = 0 := by
  have hz := (S.presentationExtensionClass_zero_iff_section B hS).2 ⟨s, hs⟩
  rw [← S.presentationExtensionClass_naturality B B' f hf, hz, map_zero]

/-- Projectivity of the quotient splits every extension detected by the presentation class. -/
theorem presentationExtensionClass_zero_of_projective [Projective S.X₃] :
    S.presentationExtensionClass B = 0 := by
  unfold presentationExtensionClass
  rw [S.projectivePresentationObstruction_eq_class B (𝟙 _)
    (by rw [S.presentationExtension_cokernelProjection_zero B, comp_zero])
    (S.g ≫ Projective.factorThru (𝟙 S.X₃) B)
    (by rw [Category.assoc, Projective.factorThru_comp])]
  apply (S.presentationObstructionClass_eq_zero_iff B _ _ _).2
  refine ⟨0, ?_⟩
  apply (cancel_mono (kernel.ι B)).1
  rw [Category.assoc, zero_comp, comp_zero, S.presentationKernelRestriction_ι,
    ← Category.assoc, S.zero, zero_comp]

end CategoryTheory.ShortComplex
