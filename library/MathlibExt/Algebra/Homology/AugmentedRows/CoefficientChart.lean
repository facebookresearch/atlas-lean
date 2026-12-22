/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.DegreeIso
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Additive coefficient charts for augmented totals

An additive functor sends a degree of the augmented total to the
corresponding degree of the cofiber of the mapped total augmentation.
The isomorphism composes the signed degree chart with the cofiber
comparison for additive functors. Its two summands have the same unit
and inverse-unit factors as the source chart.

This comparison needs the source diagonal binary biproducts. The
source total is fixed before applying the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  (H : C ⥤ D) [H.Additive]

/-- The image of the constructed total augmentation under an additive functor. -/
abbrev mappedAugmentation :
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).obj (originalTotal P) ⟶
      (H.mapHomologicalComplex (ComplexShape.down ℤ)).obj A :=
  (H.mapHomologicalComplex (ComplexShape.down ℤ)).map (totalAugmentation P A ε hε)

/-- Additivity transports each binary biproduct needed by the mapped cofiber. -/
instance mappedAugmentation_hasHomotopyCofiber :
    HomologicalComplex.HasHomotopyCofiber (mappedAugmentation P A ε hε H) where
  hasBinaryBiproduct i j hij := by
    have hj : j = i - 1 := by
      change j + 1 = i at hij
      omega
    subst j
    letI := preservesBinaryBiproducts_of_preservesBiproducts H
    exact Functor.hasBinaryBiproduct_of_preserves H
      ((originalTotal P).X (i - 1)) (A.X i)

/-- The homotopy cofiber of the mapped total augmentation. -/
abbrev mappedCofiber : ChainComplex D ℤ :=
  HomologicalComplex.homotopyCofiber (mappedAugmentation P A ε hε H)

/-- The coefficient chart combines the degree chart with the cofiber comparison. -/
def coefficientDegreeIso (n : ℤ) :
    H.obj ((augmentedTotal P A ε hε).X n) ≅ (mappedCofiber P A ε hε H).X n :=
  H.mapIso (degreeIso P A ε hε n) ≪≫
    HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
      (totalAugmentation P A ε hε) H n

/-- The forward coefficient chart applies the functor to the signed component map. -/
theorem coefficientDegreeIso_hom (n : ℤ) :
    (coefficientDegreeIso P A ε hε H n).hom =
      H.map (toCofiber P A ε hε n) ≫
        (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
          (totalAugmentation P A ε hε) H n).hom := rfl

/-- The inverse coefficient chart applies the functor to the projection formula. -/
theorem coefficientDegreeIso_inv (n : ℤ) :
    (coefficientDegreeIso P A ε hε H n).inv =
      (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
        (totalAugmentation P A ε hε) H n).inv ≫
          H.map (fromCofiber P A ε hε n) := rfl

/-- The preceding unaugmented degree maps to the first summand with the unit sign. -/
@[reassoc]
theorem map_originalInclusion_coefficientDegreeIso_hom (n : ℤ) :
    H.map (originalInclusion P A ε hε n) ≫
        (coefficientDegreeIso P A ε hε H n).hom =
      (n - 1).negOnePow • HomologicalComplex.homotopyCofiber.inlX
        (mappedAugmentation P A ε hε H) (n - 1) n
        (by change (n - 1) + 1 = n; omega) := by
  rw [coefficientDegreeIso_hom, ← Category.assoc, ← H.map_comp,
    originalInclusion_toCofiber, H.map_units_smul,
    CategoryTheory.Linear.units_smul_comp]
  congr 1
  rw [← HomologicalComplex.homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The mapped target row is the second summand of the mapped cofiber. -/
@[reassoc]
theorem map_targetInclusion_coefficientDegreeIso_hom (n : ℤ) :
    H.map (targetInclusion P A ε hε n) ≫
        (coefficientDegreeIso P A ε hε H n).hom =
      HomologicalComplex.homotopyCofiber.inrX (mappedAugmentation P A ε hε H) n := by
  rw [coefficientDegreeIso_hom, ← Category.assoc, ← H.map_comp,
    targetInclusion_toCofiber,
    HomologicalComplex.homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom]

/-- The first inverse-chart summand carries the inverse unit sign. -/
@[reassoc]
theorem mapped_inl_coefficientDegreeIso_inv (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inlX (mappedAugmentation P A ε hε H)
        (n - 1) n (by change (n - 1) + 1 = n; omega) ≫
      (coefficientDegreeIso P A ε hε H n).inv =
        ((n - 1).negOnePow)⁻¹ • H.map (originalInclusion P A ε hε n) := by
  rw [coefficientDegreeIso_inv,
    HomologicalComplex.homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc,
    ← H.map_comp, fromCofiber_inl, H.map_units_smul]

/-- The second inverse-chart summand is the mapped target inclusion. -/
@[reassoc]
theorem mapped_inr_coefficientDegreeIso_inv (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX (mappedAugmentation P A ε hε H) n ≫
        (coefficientDegreeIso P A ε hε H n).inv =
      H.map (targetInclusion P A ε hε n) := by
  rw [coefficientDegreeIso_inv,
    HomologicalComplex.homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv_assoc,
    ← H.map_comp, fromCofiber_inr]

end HomologicalComplex₂.NatRowAugmentation
