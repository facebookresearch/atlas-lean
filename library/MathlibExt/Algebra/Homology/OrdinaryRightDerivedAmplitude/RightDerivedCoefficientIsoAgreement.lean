/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.CoefficientComplexIsoAgreement
public import MathlibExt.CategoryTheory.Abelian.RightDerivedResolutionCoefficientCoherence

/-!
# Ordinary coefficient chart agreement

The existing coefficient isomorphism computed on a chosen injective resolution
has the hom and inverse of the native ordinary right-derived coefficient maps.
Consequently the coefficient isomorphism is independent of the resolution and
is natural in the original object. Its computing squares use the same actual
cochain coefficient maps as the native ordinary transformation.

The input is an original natural isomorphism between additive functors. The
computing chart and its agreement with the native map are conclusions.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The chosen-resolution coefficient chart has the actual native derived hom. -/
theorem rightDerivedCoefficientIso_hom_eq_rightDerived_app
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).hom = (e.hom.rightDerived p).app X := by
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p
  calc
    (rightDerivedCoefficientIso e I p).hom =
        (I.isoRightDerivedObj F p).hom ≫
          H.map (coefficientComplexIso e I.cocomplex).hom ≫
            (I.isoRightDerivedObj G p).inv := by
      rfl
    _ = (I.isoRightDerivedObj F p).hom ≫
        H.map ((e.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) ≫
          (I.isoRightDerivedObj G p).inv := by
      rw [coefficientComplexIso_hom_eq_mapHomologicalComplex]
    _ = (e.hom.rightDerived p).app X := (I.rightDerived_app_eq e.hom p).symm

/-- The inverse chart is the actual inverse native coefficient transformation. -/
theorem rightDerivedCoefficientIso_inv_eq_rightDerived_app
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).inv = (e.inv.rightDerived p).app X := by
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p
  calc
    (rightDerivedCoefficientIso e I p).inv =
        (I.isoRightDerivedObj G p).hom ≫
          H.map (coefficientComplexIso e I.cocomplex).inv ≫
            (I.isoRightDerivedObj F p).inv := by
      change ((I.isoRightDerivedObj G p).hom ≫
          H.map (coefficientComplexIso e I.cocomplex).inv) ≫
            (I.isoRightDerivedObj F p).inv =
        (I.isoRightDerivedObj G p).hom ≫
          H.map (coefficientComplexIso e I.cocomplex).inv ≫
            (I.isoRightDerivedObj F p).inv
      exact Category.assoc _ _ _
    _ = (I.isoRightDerivedObj G p).hom ≫
        H.map ((e.inv.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) ≫
          (I.isoRightDerivedObj F p).inv := by
      rw [coefficientComplexIso_inv_eq_mapHomologicalComplex]
    _ = (e.inv.rightDerived p).app X := (I.rightDerived_app_eq e.inv p).symm

/-- The coefficient isomorphism depends only on the original coefficient isomorphism. -/
theorem rightDerivedCoefficientIso_resolution_independent
    (e : F ≅ G) {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    rightDerivedCoefficientIso e I p = rightDerivedCoefficientIso e J p := by
  apply Iso.ext
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app,
    rightDerivedCoefficientIso_hom_eq_rightDerived_app]

/-- Arbitrary source and target resolutions give the native hom naturality square. -/
@[reassoc]
theorem rightDerivedCoefficientIso_hom_naturality
    (e : F ≅ G) {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (p : ℕ) :
    (F.rightDerived p).map f ≫ (rightDerivedCoefficientIso e J p).hom =
      (rightDerivedCoefficientIso e I p).hom ≫ (G.rightDerived p).map f := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app,
    rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  exact (e.hom.rightDerived p).naturality f

/-- The inverse chart satisfies the inverse native naturality square. -/
@[reassoc]
theorem rightDerivedCoefficientIso_inv_naturality
    (e : F ≅ G) {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (p : ℕ) :
    (G.rightDerived p).map f ≫ (rightDerivedCoefficientIso e J p).inv =
      (rightDerivedCoefficientIso e I p).inv ≫ (F.rightDerived p).map f := by
  rw [rightDerivedCoefficientIso_inv_eq_rightDerived_app,
    rightDerivedCoefficientIso_inv_eq_rightDerived_app]
  exact (e.inv.rightDerived p).naturality f

/-- The coefficient chart hom is computed by its original complex chart hom. -/
@[reassoc]
theorem rightDerivedCoefficientIso_hom_comp_model_hom
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).hom ≫ (I.isoRightDerivedObj G p).hom =
      (I.isoRightDerivedObj F p).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p).map
          (coefficientComplexIso e I.cocomplex).hom := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app,
    coefficientComplexIso_hom_eq_mapHomologicalComplex]
  exact I.rightDerived_coefficient_comp_model_hom e.hom p

/-- The inverse chart is computed by the actual inverse coefficient complex map. -/
@[reassoc]
theorem rightDerivedCoefficientIso_inv_comp_model_hom
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).inv ≫ (I.isoRightDerivedObj F p).hom =
      (I.isoRightDerivedObj G p).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p).map
          (coefficientComplexIso e I.cocomplex).inv := by
  rw [rightDerivedCoefficientIso_inv_eq_rightDerived_app,
    coefficientComplexIso_inv_eq_mapHomologicalComplex]
  exact I.rightDerived_coefficient_comp_model_hom e.inv p

/-- A lifted original morphism and a coefficient chart have their common actual model. -/
@[reassoc]
theorem rightDerivedCoefficientIso_map_comp_model_hom
    (e : F ≅ G) {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (p : ℕ) :
    (F.rightDerived p).map f ≫ (rightDerivedCoefficientIso e J p).hom ≫
        (J.isoRightDerivedObj G p).hom =
      (I.isoRightDerivedObj F p).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p).map
          ((coefficientComplexIso e I.cocomplex).hom ≫
            (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app,
    coefficientComplexIso_hom_eq_mapHomologicalComplex]
  exact InjectiveResolution.rightDerived_map_coefficient_comp_model_hom
    f I J φ comm e.hom p

/-- Reversed original coefficients give the inverse map on the same lifted model. -/
@[reassoc]
theorem rightDerivedCoefficientIso_inverse_map_comp_model_hom
    (e : F ≅ G) {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (p : ℕ) :
    (G.rightDerived p).map f ≫ (rightDerivedCoefficientIso e J p).inv ≫
        (J.isoRightDerivedObj F p).hom =
      (I.isoRightDerivedObj G p).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p).map
          ((coefficientComplexIso e I.cocomplex).inv ≫
            (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) := by
  rw [rightDerivedCoefficientIso_inv_eq_rightDerived_app,
    coefficientComplexIso_inv_eq_mapHomologicalComplex]
  exact InjectiveResolution.rightDerived_map_coefficient_comp_model_hom
    f I J φ comm e.inv p

end CategoryTheory.Functor
