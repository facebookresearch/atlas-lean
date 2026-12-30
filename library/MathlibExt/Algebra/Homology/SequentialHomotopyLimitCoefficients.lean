/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimit
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFunctorComparison

/-!
# Coefficient transport of the actual tower homotopy limit

The existing product comparison square for D_A gives a native cone map.
Together with the additive cone isomorphism and the native shift
comparison, it maps Φ(holim A) to holim(ΦA). Only preservation of the
particular tower product is used for an isomorphism conclusion.

SequentialFunctorComparison is a shared tracked source interface; its
Atlas-public qualification is recorded separately in the source packet.
No right-derived-limit comparison is assumed or duplicated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  [HasCountableProducts (CochainComplex C ℤ)] [HasCountableProducts (CochainComplex D ℤ)]
  (Φ : C ⥤ D) [Φ.Additive] (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- The actual product-comparison square as a morphism of cone arrows. -/
def sequentialCoefficientDifferenceArrow :
    Arrow.mk ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference A)) ⟶
      Arrow.mk (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ))) :=
  Arrow.homMk
    (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n => A.obj (Opposite.op n)))
    (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n => A.obj (Opposite.op n)))
    (sequentialDifference_piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) A).symm

/-- Additive coefficients and the actual product square give the unshifted cone comparison. -/
def sequentialHomotopyLimitConeCoefficientMap :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequentialHomotopyLimitCone A) ⟶
      sequentialHomotopyLimitCone (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  (mappingCone.mapHomologicalComplexIso (sequentialDifference A) Φ).hom ≫
    homotopyCofiber.mapArrowHom
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference A))
      (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))
      (fun j => ⟨j - 1, by
        change j - 1 + 1 = j
        omega⟩) (sequentialCoefficientDifferenceArrow Φ A)

/-- The comparison uses the actual coefficient image of cone(D)[-1]. -/
def sequentialHomotopyLimitCoefficientMap :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequentialHomotopyLimit A) ⟶
      sequentialHomotopyLimit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1)).hom.app
      (sequentialHomotopyLimitCone A) ≫
    (CochainComplex.shiftFunctor D (-1)).map (sequentialHomotopyLimitConeCoefficientMap Φ A)

variable [PreservesLimit (Discrete.functor (fun n => A.obj (Opposite.op n)))
  (Φ.mapHomologicalComplex (ComplexShape.up ℤ))]

/-- Preservation of the actual tower product earns the arrow comparison isomorphism. -/
def sequentialCoefficientDifferenceArrowIso :
    Arrow.mk ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference A)) ≅
      Arrow.mk (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let e : F.obj (sequentialProduct A) ≅ sequentialProduct (A ⋙ F) :=
    PreservesProduct.iso F (fun n : ℕ => A.obj (Opposite.op n))
  let p : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) :=
    piComparison F (fun n : ℕ => A.obj (Opposite.op n))
  have he : e.hom = p :=
    PreservesProduct.iso_hom F (fun n : ℕ => A.obj (Opposite.op n))
  refine Arrow.isoMk' (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F)) e e ?_
  have left : e.hom ≫ sequentialDifference (A ⋙ F) =
      p ≫ sequentialDifference (A ⋙ F) :=
    congrArg (fun q => q ≫ sequentialDifference (A ⋙ F)) he
  have right : F.map (sequentialDifference A) ≫ p =
      F.map (sequentialDifference A) ≫ e.hom :=
    congrArg (fun q => F.map (sequentialDifference A) ≫ q) he.symm
  exact left.trans ((sequentialDifference_piComparison F A).symm.trans right)

-- Retain the legacy biproduct instance arguments of the arrow comparison law.
set_option linter.unusedSectionVars false in
/-- The earned arrow isomorphism retains the original product-comparison square. -/
@[simp]
theorem sequentialCoefficientDifferenceArrowIso_hom :
    (sequentialCoefficientDifferenceArrowIso Φ A).hom =
      sequentialCoefficientDifferenceArrow Φ A := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let e : F.obj (sequentialProduct A) ≅ sequentialProduct (A ⋙ F) :=
    PreservesProduct.iso F (fun n : ℕ => A.obj (Opposite.op n))
  let p : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) :=
    piComparison F (fun n : ℕ => A.obj (Opposite.op n))
  have he : e.hom = p :=
    PreservesProduct.iso_hom F (fun n : ℕ => A.obj (Opposite.op n))
  apply Arrow.hom_ext
  · change e.hom = p
    exact he
  · change e.hom = p
    exact he

/-- The actual product preservation, additive cone and shift comparisons earn the holim iso. -/
def sequentialHomotopyLimitCoefficientIso :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequentialHomotopyLimit A) ≅
      sequentialHomotopyLimit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let S : CochainComplex D ℤ ⥤ CochainComplex D ℤ := CochainComplex.shiftFunctor D (-1)
  let K := sequentialHomotopyLimitCone A
  let commute : F.obj ((CochainComplex.shiftFunctor C (-1)).obj K) ≅ S.obj (F.obj K) :=
    (F.commShiftIso (-1 : ℤ)).app K
  let additiveCone : F.obj K ≅ mappingCone (F.map (sequentialDifference A)) :=
    mappingCone.mapHomologicalComplexIso (sequentialDifference A) Φ
  let arrow : Arrow.mk (F.map (sequentialDifference A)) ≅
      Arrow.mk (sequentialDifference (A ⋙ F)) :=
    sequentialCoefficientDifferenceArrowIso Φ A
  let cone : mappingCone (F.map (sequentialDifference A)) ≅
      sequentialHomotopyLimitCone (A ⋙ F) :=
    homotopyCofiber.mapArrowIso (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F))
      (fun j => ⟨j - 1, by
        change j - 1 + 1 = j
        omega⟩) arrow
  change F.obj ((CochainComplex.shiftFunctor C (-1)).obj K) ≅
    S.obj (sequentialHomotopyLimitCone (A ⋙ F))
  exact commute ≪≫ S.mapIso (additiveCone ≪≫ cone)

/-- The earned coefficient isomorphism has the previously constructed actual map as its hom. -/
@[simp]
theorem sequentialHomotopyLimitCoefficientIso_hom :
    (sequentialHomotopyLimitCoefficientIso Φ A).hom =
      sequentialHomotopyLimitCoefficientMap Φ A := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let S : CochainComplex D ℤ ⥤ CochainComplex D ℤ := CochainComplex.shiftFunctor D (-1)
  let K := sequentialHomotopyLimitCone A
  let commute : F.obj ((CochainComplex.shiftFunctor C (-1)).obj K) ≅ S.obj (F.obj K) :=
    (F.commShiftIso (-1 : ℤ)).app K
  let additiveCone : F.obj K ≅ mappingCone (F.map (sequentialDifference A)) :=
    mappingCone.mapHomologicalComplexIso (sequentialDifference A) Φ
  let H : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j := fun j => ⟨j - 1, by
    change j - 1 + 1 = j
    omega⟩
  let comparison (a : Arrow.mk (F.map (sequentialDifference A)) ⟶
      Arrow.mk (sequentialDifference (A ⋙ F))) :
      F.obj ((CochainComplex.shiftFunctor C (-1)).obj K) ⟶
        S.obj (sequentialHomotopyLimitCone (A ⋙ F)) :=
    commute.hom ≫ S.map (additiveCone.hom ≫
      homotopyCofiber.mapArrowHom (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F))
        H a)
  change comparison (sequentialCoefficientDifferenceArrowIso Φ A).hom =
    comparison (sequentialCoefficientDifferenceArrow Φ A)
  exact congrArg comparison (sequentialCoefficientDifferenceArrowIso_hom Φ A)

/-- The particular product preservation earns the isomorphism of the actual holim map. -/
instance isIso_sequentialHomotopyLimitCoefficientMap :
    IsIso (sequentialHomotopyLimitCoefficientMap Φ A) := by
  rw [← sequentialHomotopyLimitCoefficientIso_hom]
  exact Iso.isIso_hom _

end CochainComplex
