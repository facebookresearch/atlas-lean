/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.ArrowCoefficientNaturality

/-!
# Arbitrary coefficient transformations on the cofiber sequence

A natural transformation σ between additive coefficient functors gives the native
square between their mapped arrows. The native cofiber comparison is natural for
this square, by its two inclusion coordinates and the naturality of σ. The signed
shift comparison has the same property. Together they make the coefficient
comparison of complete sequences natural in σ, with no invertibility assumption
on its components.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {H J : C ⥤ D} [H.Additive] [J.Additive]
  (σ : H ⟶ J) {A B : ChainComplex C ℤ} (φ : A ⟶ B)

/-- The coefficient transformation uses the native map of arrows of complexes. -/
def coefficientArrowSquare :
    Arrow.mk ((H.mapHomologicalComplex (.down ℤ)).map φ) ⟶
      Arrow.mk ((J.mapHomologicalComplex (.down ℤ)).map φ) :=
  ((Functor.mapArrowFunctor (ChainComplex C ℤ) (ChainComplex D ℤ)).map
    (NatTrans.mapHomologicalComplex σ (.down ℤ))).app (Arrow.mk φ)

/-- Its source component is the coefficient transformation on the source complex. -/
@[simp]
theorem coefficientArrowSquare_left :
    (coefficientArrowSquare σ φ).left =
      (NatTrans.mapHomologicalComplex σ (.down ℤ)).app A := by
  rfl

/-- Its target component is the coefficient transformation on the target complex. -/
@[simp]
theorem coefficientArrowSquare_right :
    (coefficientArrowSquare σ φ).right =
      (NatTrans.mapHomologicalComplex σ (.down ℤ)).app B := by
  rfl

/-- The native cofiber coefficient comparison is natural for an arbitrary σ. -/
@[reassoc]
theorem cofiberCoefficientIso_transformation :
    (NatTrans.mapHomologicalComplex σ (.down ℤ)).app (homotopyCofiber φ) ≫
      (homotopyCofiber.mapHomologicalComplexObjIso φ J).hom =
    (homotopyCofiber.mapHomologicalComplexObjIso φ H).hom ≫
      homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((J.mapHomologicalComplex (.down ℤ)).map φ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        (coefficientArrowSquare σ φ) := by
  apply HomologicalComplex.hom_ext
  intro i
  change σ.app ((homotopyCofiber φ).X i) ≫
      (homotopyCofiber.mapHomologicalComplexObjXIso φ J i).hom =
    (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).hom ≫
      (homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((J.mapHomologicalComplex (.down ℤ)).map φ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        (coefficientArrowSquare σ φ)).f i
  apply (cancel_epi (homotopyCofiber.mapHomologicalComplexObjXIso φ H i).inv).1
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let comparison : J.obj (homotopyCofiber.X φ i) ⟶
      homotopyCofiber.X ((J.mapHomologicalComplex (.down ℤ)).map φ) i :=
    (homotopyCofiber.mapHomologicalComplexObjXIso φ J i).hom
  apply homotopyCofiber.ext_from_X ((H.mapHomologicalComplex (.down ℤ)).map φ)
    (i - 1) i (by simp [ComplexShape.down_Rel])
  · simp only [← Category.assoc,
      homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv]
    rw [Category.assoc]
    let inclusion : A.X (i - 1) ⟶ homotopyCofiber.X φ i :=
      homotopyCofiber.inlX φ (i - 1) i (by simp [ComplexShape.down_Rel])
    change H.map inclusion ≫ σ.app (homotopyCofiber.X φ i) ≫ comparison = _
    calc
      _ = σ.app (A.X (i - 1)) ≫ J.map inclusion ≫ comparison := by
        exact σ.naturality_assoc inclusion comparison
      _ = _ := by
        dsimp only [inclusion, comparison]
        rw [map_inlX_coefficientIso_hom]
        exact (inlX_mapArrowHom_f _ _ (coefficientArrowSquare σ φ) i).symm
  · simp only [← Category.assoc,
      homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv]
    rw [Category.assoc]
    let inclusion : B.X i ⟶ homotopyCofiber.X φ i := homotopyCofiber.inrX φ i
    change H.map inclusion ≫ σ.app (homotopyCofiber.X φ i) ≫ comparison = _
    calc
      _ = σ.app (B.X i) ≫ J.map inclusion ≫ comparison := by
        exact σ.naturality_assoc inclusion comparison
      _ = _ := by
        dsimp only [inclusion, comparison]
        rw [homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom]
        exact (inrX_mapArrowHom_f _ _ (coefficientArrowSquare σ φ) i).symm

/-- The signed-shift coefficient comparison is natural for the same σ. -/
@[reassoc]
theorem shiftCoefficientIso_transformation :
    (NatTrans.mapHomologicalComplex σ (.down ℤ)).app (cofiberShift A) ≫
      (shiftCoefficientIso J A).hom =
    (shiftCoefficientIso H A).hom ≫
      sourceShiftMap ((NatTrans.mapHomologicalComplex σ (.down ℤ)).app A) := by
  apply HomologicalComplex.hom_ext
  intro i
  change σ.app (A.X (i - 1)) ≫ 𝟙 _ = 𝟙 _ ≫ σ.app (A.X (i - 1))
  rw [Category.comp_id, Category.id_comp]

/-- The complete sequence comparison respects arbitrary coefficient transformations. -/
@[reassoc]
theorem sequenceCoefficientIso_transformation :
    (cofiberSequence φ).mapNatTrans (NatTrans.mapHomologicalComplex σ (.down ℤ)) ≫
      (sequenceCoefficientIso J φ).hom =
    (sequenceCoefficientIso H φ).hom ≫
      sequenceMap ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((J.mapHomologicalComplex (.down ℤ)).map φ) (coefficientArrowSquare σ φ) := by
  apply ShortComplex.Hom.ext
  · change (NatTrans.mapHomologicalComplex σ (.down ℤ)).app B ≫ 𝟙 _ =
      𝟙 _ ≫ (NatTrans.mapHomologicalComplex σ (.down ℤ)).app B
    rw [Category.comp_id, Category.id_comp]
  · exact cofiberCoefficientIso_transformation σ φ
  · exact shiftCoefficientIso_transformation (A := A) σ

end HomologicalComplex.CofiberCoefficients
