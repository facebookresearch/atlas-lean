/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.SequenceMaps

/-!
# Coefficient naturality in the original arrow

An original commuting square gives native cofiber maps before and after applying
an additive coefficient functor. Their two inclusion characteristics imply that
the native coefficient comparison commutes with the square. The signed-shift
comparison has the same naturality, so the complete short exact sequences form
a commuting square. Neither component of the original square needs to be monic,
epic or invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive]
  {A B A' B' : ChainComplex C ℤ} (φ : A ⟶ B) (ψ : A' ⟶ B')

/-- The native cofiber coefficient comparison is natural in every original arrow square. -/
@[reassoc]
theorem cofiberCoefficientIso_arrow_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (H.mapHomologicalComplex (.down ℤ)).map
        (homotopyCofiber.mapArrowHom φ ψ
          (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) ≫
      (homotopyCofiber.mapHomologicalComplexObjIso ψ H).hom =
    (homotopyCofiber.mapHomologicalComplexObjIso φ H).hom ≫
      homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a) := by
  apply HomologicalComplex.hom_ext
  intro i
  change H.map ((homotopyCofiber.mapArrowHom φ ψ
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a).f i) ≫
      (homotopyCofiber.mapHomologicalComplexObjXIso ψ H i).hom =
    (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).hom ≫
      (homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a)).f i
  apply (cancel_epi (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).inv).1
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply homotopyCofiber.ext_from_X ((H.mapHomologicalComplex (.down ℤ)).map φ)
    (i - 1) i (by simp [ComplexShape.down_Rel])
  · simp only [← Category.assoc,
      homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv]
    rw [← H.map_comp, inlX_mapArrowHom_f, H.map_comp, Category.assoc,
      map_inlX_coefficientIso_hom]
    exact (inlX_mapArrowHom_f _ _
      ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a) i).symm
  · simp only [← Category.assoc,
      homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv]
    rw [← H.map_comp, inrX_mapArrowHom_f, H.map_comp, Category.assoc,
      homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom]
    exact (inrX_mapArrowHom_f _ _
      ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a) i).symm

/-- The identity-component shift comparison is natural in the original source map. -/
@[reassoc]
theorem shiftCoefficientIso_naturality (a : A ⟶ A') :
    (H.mapHomologicalComplex (.down ℤ)).map (sourceShiftMap a) ≫
      (shiftCoefficientIso H A').hom =
    (shiftCoefficientIso H A).hom ≫
      sourceShiftMap ((H.mapHomologicalComplex (.down ℤ)).map a) := by
  apply HomologicalComplex.hom_ext
  intro i
  change H.map (a.f (i - 1)) ≫ 𝟙 _ = 𝟙 _ ≫ H.map (a.f (i - 1))
  rw [Category.comp_id, Category.id_comp]

/-- The complete sequence coefficient comparison is natural in the original arrow square. -/
@[reassoc]
theorem sequenceCoefficientIso_arrow_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    ((H.mapHomologicalComplex (.down ℤ)).mapShortComplex).map (sequenceMap φ ψ a) ≫
      (sequenceCoefficientIso H ψ).hom =
    (sequenceCoefficientIso H φ).hom ≫
      sequenceMap ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a) := by
  apply ShortComplex.Hom.ext
  · change (H.mapHomologicalComplex (.down ℤ)).map a.right ≫ 𝟙 _ =
      𝟙 _ ≫ (H.mapHomologicalComplex (.down ℤ)).map a.right
    rw [Category.comp_id, Category.id_comp]
  · exact cofiberCoefficientIso_arrow_naturality H φ ψ a
  · exact shiftCoefficientIso_naturality H a.left

/-- The cofiber sequence is a functor of the original arrow. -/
def sequenceFunctor : Arrow (ChainComplex C ℤ) ⥤ ShortComplex (ChainComplex C ℤ) where
  obj a := cofiberSequence a.hom
  map a := sequenceMap _ _ a
  map_id a := sequenceMap_id _
  map_comp a b := sequenceMap_comp _ _ _ a b

/-- Additive coefficients give a natural isomorphism of complete sequence functors. -/
def sequenceCoefficientNatIso :
    sequenceFunctor (C := C) ⋙ (H.mapHomologicalComplex (.down ℤ)).mapShortComplex ≅
      (H.mapHomologicalComplex (.down ℤ)).mapArrow ⋙ sequenceFunctor (C := D) :=
  NatIso.ofComponents (fun a => sequenceCoefficientIso H a.hom)
    (by intro a b f; exact sequenceCoefficientIso_arrow_naturality H a.hom b.hom f)

end HomologicalComplex.CofiberCoefficients
