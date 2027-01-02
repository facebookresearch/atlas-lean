/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiberSequence
public import Mathlib.Algebra.Homology.Additive

/-!
# Additive coefficients on the complete cofiber sequence

For an integer chain map φ : A → B, its cofiber sequence has terms B, cofiber φ,
and the signed shift of A. An additive functor H compares this entire sequence
with the sequence of H(φ). The middle comparison is Mathlib's cofiber comparison;
the last comparison has identity components and uses preservation of negation.
The two sequence squares retain the cofiber inclusion and projection. No global
preservation of kernels, cokernels or homology by H is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive]

/-- Additive coefficients commute with the signed cofiber shift through identity components. -/
def shiftCoefficientIso (A : ChainComplex C ℤ) :
    (H.mapHomologicalComplex (.down ℤ)).obj (cofiberShift A) ≅
      cofiberShift ((H.mapHomologicalComplex (.down ℤ)).obj A) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (by intros; simp [cofiberShift])

/-- The forward shift comparison fixes the object in every degree. -/
@[simp]
theorem shiftCoefficientIso_hom_f (A : ChainComplex C ℤ) (i : ℤ) :
    (shiftCoefficientIso H A).hom.f i = 𝟙 (H.obj (A.X (i - 1))) := by
  rfl

/-- The inverse shift comparison has the same identity component. -/
@[simp]
theorem shiftCoefficientIso_inv_f (A : ChainComplex C ℤ) (i : ℤ) :
    (shiftCoefficientIso H A).inv.f i = 𝟙 (H.obj (A.X (i - 1))) := by
  rfl

variable {A B : ChainComplex C ℤ} (φ : A ⟶ B)

/-- The forward native comparison sends the mapped first inclusion to the first inclusion. -/
@[reassoc]
theorem map_inlX_coefficientIso_hom (i : ℤ) :
    H.map (homotopyCofiber.inlX φ (i - 1) i (by simp [ComplexShape.down_Rel])) ≫
        (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).hom =
      homotopyCofiber.inlX ((H.mapHomologicalComplex (.down ℤ)).map φ)
        (i - 1) i (by simp [ComplexShape.down_Rel]) := by
  apply (cancel_mono (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv]

/-- The forward native cofiber comparison respects the first projection in each degree. -/
@[reassoc]
theorem cofiberCoefficientIso_hom_fst (i : ℤ) :
    (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).hom ≫
        homotopyCofiber.fstX ((H.mapHomologicalComplex (.down ℤ)).map φ)
          i (i - 1) (by simp [ComplexShape.down_Rel]) =
      H.map (homotopyCofiber.fstX φ i (i - 1)
        (by simp [ComplexShape.down_Rel])) := by
  apply (cancel_epi (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).inv).1
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply homotopyCofiber.ext_from_X ((H.mapHomologicalComplex (.down ℤ)).map φ)
    (i - 1) i (by simp [ComplexShape.down_Rel])
  · rw [← Category.assoc, homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv,
      ← H.map_comp, homotopyCofiber.inlX_fstX, homotopyCofiber.inlX_fstX, H.map_id]
    change 𝟙 (H.obj (A.X (i - 1))) = 𝟙 (H.obj (A.X (i - 1)))
    rfl
  · rw [← Category.assoc, homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv,
      ← H.map_comp, homotopyCofiber.inrX_fstX, homotopyCofiber.inrX_fstX, H.map_zero]

/-- The coefficient comparison preserves the complete cofiber projection chain map. -/
@[reassoc]
theorem cofiberProjection_coefficients :
    (homotopyCofiber.mapHomologicalComplexObjIso φ H).hom ≫
        cofiberProjection ((H.mapHomologicalComplex (.down ℤ)).map φ) =
      (H.mapHomologicalComplex (.down ℤ)).map (cofiberProjection φ) ≫
        (shiftCoefficientIso H A).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  change (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).hom ≫
      homotopyCofiber.fstX ((H.mapHomologicalComplex (.down ℤ)).map φ)
        i (i - 1) (by simp [ComplexShape.down_Rel]) =
    H.map (homotopyCofiber.fstX φ i (i - 1)
      (by simp [ComplexShape.down_Rel])) ≫ 𝟙 _
  rw [Category.comp_id]
  exact cofiberCoefficientIso_hom_fst H φ i

/-- Applying coefficients to the degreewise split cofiber sequence gives the sequence
of the mapped arrow. -/
def sequenceCoefficientIso :
    (cofiberSequence φ).map (H.mapHomologicalComplex (.down ℤ)) ≅
      cofiberSequence ((H.mapHomologicalComplex (.down ℤ)).map φ) :=
  ShortComplex.isoMk (Iso.refl _)
    (homotopyCofiber.mapHomologicalComplexObjIso φ H) (shiftCoefficientIso H A)
    (by
      change 𝟙 _ ≫ cofiberInr ((H.mapHomologicalComplex (.down ℤ)).map φ) =
        (H.mapHomologicalComplex (.down ℤ)).map (cofiberInr φ) ≫
          (homotopyCofiber.mapHomologicalComplexObjIso φ H).hom
      rw [Category.id_comp]
      exact (homotopyCofiber.inr_mapHomologicalComplexObjIso_hom φ H).symm)
    (cofiberProjection_coefficients H φ)

/-- The sequence comparison fixes its first term, the mapped target complex. -/
@[simp]
theorem sequenceCoefficientIso_hom_τ₁ :
    (sequenceCoefficientIso H φ).hom.τ₁ =
      𝟙 ((H.mapHomologicalComplex (.down ℤ)).obj B) := by
  rfl

/-- The sequence comparison uses the native cofiber isomorphism in the middle term. -/
@[simp]
theorem sequenceCoefficientIso_hom_τ₂ :
    (sequenceCoefficientIso H φ).hom.τ₂ =
      (homotopyCofiber.mapHomologicalComplexObjIso φ H).hom := by
  rfl

/-- The last term is the constructed comparison of the signed shifts. -/
@[simp]
theorem sequenceCoefficientIso_hom_τ₃ :
    (sequenceCoefficientIso H φ).hom.τ₃ = (shiftCoefficientIso H A).hom := by
  rfl

/-- Additive coefficients preserve this short exact sequence without being exact globally. -/
theorem mappedSequence_shortExact :
    ((cofiberSequence φ).map (H.mapHomologicalComplex (.down ℤ))).ShortExact :=
  ShortComplex.shortExact_of_iso (sequenceCoefficientIso H φ).symm
    (cofiberSequence_shortExact ((H.mapHomologicalComplex (.down ℤ)).map φ))

end HomologicalComplex.CofiberCoefficients
