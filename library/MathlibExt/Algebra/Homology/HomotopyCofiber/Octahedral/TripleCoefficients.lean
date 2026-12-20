/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.HomotopyCoherence
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Coefficients

/-!
# Additive coefficients of the three-map cofiber faces

The functor composition law identifies each mapped triple with the
corresponding triple of mapped chain maps. The native cofiber chart
and this actual equality give both bracketed triple coefficient
isomorphisms. They commute with the original associator and with the
outer first face. The original arrow squares compute every map, using
only the additivity of the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.CofiberComposition

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A B E K : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K)
variable (H : C ⥤ D) [H.Additive]
local notation "FH" => H.mapHomologicalComplex (.down ℤ)

/-- The left triple coefficient chart is constructed from the actual two composition laws. -/
def tripleLeftCoefficientIso :
    FH.obj (homotopyCofiber ((α ≫ β) ≫ γ)) ≅
      homotopyCofiber ((FH.map α ≫ FH.map β) ≫ FH.map γ) :=
  homotopyCofiber.mapHomologicalComplexObjIso ((α ≫ β) ≫ γ) H ≪≫
    homotopyCofiber.mapArrowIso (FH.map ((α ≫ β) ≫ γ))
      ((FH.map α ≫ FH.map β) ≫ FH.map γ)
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by simp))

/-- The right triple coefficient chart uses the other actual bracketing. -/
def tripleRightCoefficientIso :
    FH.obj (homotopyCofiber (α ≫ (β ≫ γ))) ≅
      homotopyCofiber (FH.map α ≫ (FH.map β ≫ FH.map γ)) :=
  homotopyCofiber.mapHomologicalComplexObjIso (α ≫ (β ≫ γ)) H ≪≫
    homotopyCofiber.mapArrowIso (FH.map (α ≫ (β ≫ γ)))
      (FH.map α ≫ (FH.map β ≫ FH.map γ))
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by simp))

/-- The two actual triple charts commute with the cofiber associator. -/
@[reassoc] theorem associator_coefficients :
    FH.map (associatorIso α β γ).hom ≫ (tripleRightCoefficientIso α β γ H).hom =
      (tripleLeftCoefficientIso α β γ H).hom ≫
        (associatorIso (FH.map α) (FH.map β) (FH.map γ)).hom := by
  unfold associatorIso tripleLeftCoefficientIso tripleRightCoefficientIso
  simp only [Iso.trans_hom]
  rw [← Category.assoc]
  unfold homotopyCofiber.mapArrowIso
  rw [HomologicalComplex.CofiberCoefficients.cofiberCoefficientIso_arrow_naturality
    (H := H) (φ := (α ≫ β) ≫ γ) (ψ := α ≫ (β ≫ γ))
    (associatorArrowIso α β γ).hom]
  simp only [Category.assoc]
  congr 1
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [associatorArrowIso]

/-- The left triple chart retains the original final target coefficient image. -/
@[reassoc] theorem inr_tripleLeftCoefficientIso :
    FH.map (homotopyCofiber.inr ((α ≫ β) ≫ γ)) ≫
      (tripleLeftCoefficientIso α β γ H).hom =
        homotopyCofiber.inr ((FH.map α ≫ FH.map β) ≫ FH.map γ) := by
  unfold tripleLeftCoefficientIso
  rw [Iso.trans_hom, ← Category.assoc,
    homotopyCofiber.inr_mapHomologicalComplexObjIso_hom]
  unfold homotopyCofiber.mapArrowIso homotopyCofiber.mapArrowHom
  rw [homotopyCofiber.inr_desc]
  simp

/-- The right triple chart retains the same original final target. -/
@[reassoc] theorem inr_tripleRightCoefficientIso :
    FH.map (homotopyCofiber.inr (α ≫ (β ≫ γ))) ≫
      (tripleRightCoefficientIso α β γ H).hom =
        homotopyCofiber.inr (FH.map α ≫ (FH.map β ≫ FH.map γ)) := by
  unfold tripleRightCoefficientIso
  rw [Iso.trans_hom, ← Category.assoc,
    homotopyCofiber.inr_mapHomologicalComplexObjIso_hom]
  unfold homotopyCofiber.mapArrowIso homotopyCofiber.mapArrowHom
  rw [homotopyCofiber.inr_desc]
  simp

/-- The original direct first face retains its computed coefficient map. -/
@[reassoc] theorem first_direct_coefficients :
    FH.map (first α (β ≫ γ)) ≫ (tripleRightCoefficientIso α β γ H).hom =
      (homotopyCofiber.mapHomologicalComplexObjIso α H).hom ≫
        first (FH.map α) (FH.map β ≫ FH.map γ) := by
  unfold first tripleRightCoefficientIso
  rw [Iso.trans_hom, ← Category.assoc]
  rw [HomologicalComplex.CofiberCoefficients.cofiberCoefficientIso_arrow_naturality
    (H := H) (φ := α) (ψ := α ≫ (β ≫ γ)) (firstSquare α (β ≫ γ))]
  rw [Category.assoc]
  congr 1
  unfold homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [firstSquare]

/-- The iterated original first face has exactly the same coefficient readout. -/
theorem first_iterated_coefficients :
    FH.map (first α β ≫ first (α ≫ β) γ ≫ (associatorIso α β γ).hom) ≫
      (tripleRightCoefficientIso α β γ H).hom =
    (homotopyCofiber.mapHomologicalComplexObjIso α H).hom ≫
      first (FH.map α) (FH.map β ≫ FH.map γ) := by
  rw [first_face]
  exact first_direct_coefficients α β γ H

/-- The original two outer homotopy constructions remain equal after additive coefficients. -/
theorem mapped_nullHomotopy_coherence :
    H.mapHomotopy (leftNullHomotopy α β γ) =
      H.mapHomotopy (rightNullHomotopy α β γ) := by
  rw [nullHomotopy_coherence]

end HomologicalComplex.CofiberOctahedral
