/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.LocalHomology

/-!
# Local cofiber homology charts in original arrow diagrams

The local homology chart combines the native cofiber coefficient comparison with
the canonical short-complex homology isomorphism. Each factor is natural in an
original arrow square. Their composite therefore transports homology classes in
the same square, using only local preservation at the two cofiber degrees under
consideration. Noninvertible original arrow squares are allowed.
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

/-- The inverse native cofiber comparison retains the original arrow-square order. -/
@[reassoc]
theorem cofiberCoefficientIso_inv_arrow_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a) ≫
      (homotopyCofiber.mapHomologicalComplexObjIso ψ H).inv =
    (homotopyCofiber.mapHomologicalComplexObjIso φ H).inv ≫
      (H.mapHomologicalComplex (.down ℤ)).map
        (homotopyCofiber.mapArrowHom φ ψ
          (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) := by
  apply (cancel_mono (homotopyCofiber.mapHomologicalComplexObjIso ψ H).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cofiberCoefficientIso_arrow_naturality]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The inverse cofiber comparison is natural after applying the native homology functor. -/
@[reassoc]
theorem cofiberCoefficientIso_homology_inv_naturality
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ℤ) :
    homologyMap (homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a)) i ≫
      homologyMap (homotopyCofiber.mapHomologicalComplexObjIso ψ H).inv i =
    homologyMap (homotopyCofiber.mapHomologicalComplexObjIso φ H).inv i ≫
      homologyMap ((H.mapHomologicalComplex (.down ℤ)).map
        (homotopyCofiber.mapArrowHom φ ψ
          (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a)) i := by
  let homology := homologyFunctor D (.down ℤ) i
  have h := congrArg homology.map (cofiberCoefficientIso_inv_arrow_naturality H φ ψ a)
  change
    homology.map (homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a)) ≫
      homology.map (homotopyCofiber.mapHomologicalComplexObjIso ψ H).inv =
    homology.map (homotopyCofiber.mapHomologicalComplexObjIso φ H).inv ≫
      homology.map ((H.mapHomologicalComplex (.down ℤ)).map
        (homotopyCofiber.mapArrowHom φ ψ
          (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a))
  simp only [Functor.map_comp] at h
  exact h

variable (i : ℤ)
  [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
  [H.PreservesLeftHomologyOf ((homotopyCofiber ψ).sc i)]

/-- The canonical local cofiber homology chart is natural in an original arrow square. -/
@[reassoc]
theorem homologyCoefficientIso_arrow_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    homologyMap (homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a)) i ≫
      (homologyCoefficientIso H ψ i).hom =
    (homologyCoefficientIso H φ i).hom ≫
      H.map (homologyMap (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) := by
  let f := homotopyCofiber.mapArrowHom φ ψ
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a
  have hN :
      homologyMap ((H.mapHomologicalComplex (.down ℤ)).map f) i ≫
          (((homotopyCofiber ψ).sc i).mapHomologyIso H).hom =
        (((homotopyCofiber φ).sc i).mapHomologyIso H).hom ≫
          H.map (homologyMap f i) := by
    exact ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor C (.down ℤ) i).map f) H
  dsimp only [homologyCoefficientIso, homologyMapIso, Iso.trans, Iso.symm]
  rw [← Category.assoc, cofiberCoefficientIso_homology_inv_naturality,
    Category.assoc, hN, ← Category.assoc]

/-- Transporting a mapped cofiber class through an original square has the expected readout. -/
theorem homologyCoefficientIso_class_naturality {Z : D}
    (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (x : Z ⟶ (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i) :
    (x ≫ homologyMap (homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a)) i) ≫
      (homologyCoefficientIso H ψ i).hom =
    (x ≫ (homologyCoefficientIso H φ i).hom) ≫
      H.map (homologyMap (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) := by
  rw [Category.assoc, homologyCoefficientIso_arrow_naturality, ← Category.assoc]

end HomologicalComplex.CofiberCoefficients
