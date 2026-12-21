/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.RightDerivedCoefficientIsoAgreement

/-!
# Coherence of ordinary coefficient isomorphism charts

Native coefficient functoriality identifies the identity, inverse and composite
of the existing computing charts, even when their chosen resolutions differ.
Changing the original coefficient basis also changes the ordinary derived map
by those actual chart homs and inverses.

These statements use original natural isomorphisms and original coefficient
transformations. They do not take a desired derived comparison as input.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe uC vC uD vD uι

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The original identity coefficient has the native identity computing chart. -/
@[simp]
theorem rightDerivedCoefficientIso_refl
    {X : C} (I : InjectiveResolution X) (p : ℕ) :
    rightDerivedCoefficientIso (Iso.refl F) I p = Iso.refl ((F.rightDerived p).obj X) := by
  apply Iso.ext
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  have h := congrArg (fun α => α.app X) (NatTrans.rightDerived_id F p)
  exact h

/-- Reversing the original coefficient isomorphism reverses any resolution chart. -/
theorem rightDerivedCoefficientIso_symm
    (e : F ≅ G) {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).symm = rightDerivedCoefficientIso e.symm J p := by
  apply Iso.ext
  change (rightDerivedCoefficientIso e I p).inv =
    (rightDerivedCoefficientIso e.symm J p).hom
  rw [rightDerivedCoefficientIso_inv_eq_rightDerived_app,
    rightDerivedCoefficientIso_hom_eq_rightDerived_app]

/-- Composition uses the actual native maps and permits different middle charts. -/
theorem rightDerivedCoefficientIso_trans
    {H : C ⥤ D} [H.Additive] (e : F ≅ G) (e' : G ≅ H)
    {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    rightDerivedCoefficientIso (e ≪≫ e') I p =
      rightDerivedCoefficientIso e I p ≪≫ rightDerivedCoefficientIso e' J p := by
  apply Iso.ext
  change (rightDerivedCoefficientIso (e ≪≫ e') I p).hom =
    (rightDerivedCoefficientIso e I p).hom ≫ (rightDerivedCoefficientIso e' J p).hom
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app,
    rightDerivedCoefficientIso_hom_eq_rightDerived_app,
    rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  change ((e.hom ≫ e'.hom).rightDerived p).app X =
    (e.hom.rightDerived p).app X ≫ (e'.hom.rightDerived p).app X
  rw [NatTrans.rightDerived_comp]
  rfl

/-- A hom chart and an inverse chart cancel across different chosen resolutions. -/
@[reassoc]
theorem rightDerivedCoefficientIso_hom_inv_different_resolutions
    (e : F ≅ G) {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).hom ≫ (rightDerivedCoefficientIso e J p).inv =
      𝟙 ((F.rightDerived p).obj X) := by
  have h := rightDerivedCoefficientIso_resolution_independent e I J p
  rw [← h, Iso.hom_inv_id]

/-- The inverse/hom cancellation has the same resolution-independent meaning. -/
@[reassoc]
theorem rightDerivedCoefficientIso_inv_hom_different_resolutions
    (e : F ≅ G) {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).inv ≫ (rightDerivedCoefficientIso e J p).hom =
      𝟙 ((G.rightDerived p).obj X) := by
  have h := rightDerivedCoefficientIso_resolution_independent e I J p
  rw [← h, Iso.inv_hom_id]

/-- An ordinary coefficient map followed by an original isomorphism uses its chart hom. -/
theorem rightDerived_coefficient_comp_chart
    {H : C ⥤ D} [H.Additive] (α : F ⟶ G) (e : G ≅ H)
    {X : C} (I : InjectiveResolution X) (p : ℕ) :
    ((α ≫ e.hom).rightDerived p).app X =
      (α.rightDerived p).app X ≫ (rightDerivedCoefficientIso e I p).hom := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app, NatTrans.rightDerived_comp]
  rfl

/-- Preceding a coefficient map by an original isomorphism uses the same native chart. -/
theorem rightDerived_chart_comp_coefficient
    {H : C ⥤ D} [H.Additive] (e : F ≅ G) (α : G ⟶ H)
    {X : C} (I : InjectiveResolution X) (p : ℕ) :
    ((e.hom ≫ α).rightDerived p).app X =
      (rightDerivedCoefficientIso e I p).hom ≫ (α.rightDerived p).app X := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app, NatTrans.rightDerived_comp]
  rfl

/-- Changing original coefficient bases conjugates the actual ordinary derived map. -/
theorem rightDerivedCoefficientIso_change_coefficients
    {F' G' : C ⥤ D} [F'.Additive] [G'.Additive]
    (e : F ≅ F') (e' : G ≅ G') (α : F ⟶ G)
    {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    ((e.inv ≫ α ≫ e'.hom).rightDerived p).app X =
      (rightDerivedCoefficientIso e I p).inv ≫
        (α.rightDerived p).app X ≫ (rightDerivedCoefficientIso e' J p).hom := by
  rw [rightDerivedCoefficientIso_inv_eq_rightDerived_app,
    rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  simp only [NatTrans.rightDerived_comp, NatTrans.comp_app]

/-- The changed coefficient map satisfies its original-basis chart square. -/
@[reassoc]
theorem rightDerivedCoefficientIso_change_coefficients_hom_square
    {F' G' : C ⥤ D} [F'.Additive] [G'.Additive]
    (e : F ≅ F') (e' : G ≅ G') (α : F ⟶ G)
    {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).hom ≫
        ((e.inv ≫ α ≫ e'.hom).rightDerived p).app X =
      (α.rightDerived p).app X ≫ (rightDerivedCoefficientIso e' J p).hom := by
  rw [rightDerivedCoefficientIso_change_coefficients e e' α I J p]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The inverse target chart gives the other side of the same basis-change square. -/
@[reassoc]
theorem rightDerivedCoefficientIso_change_coefficients_inv_square
    {F' G' : C ⥤ D} [F'.Additive] [G'.Additive]
    (e : F ≅ F') (e' : G ≅ G') (α : F ⟶ G)
    {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    ((e.inv ≫ α ≫ e'.hom).rightDerived p).app X ≫
        (rightDerivedCoefficientIso e' J p).inv =
      (rightDerivedCoefficientIso e I p).inv ≫ (α.rightDerived p).app X := by
  rw [rightDerivedCoefficientIso_change_coefficients e e' α I J p]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The complex coefficient chart computes the same original change of basis. -/
theorem coefficientComplexIso_change_coefficients
    {F' G' : C ⥤ D} [F'.Additive] [G'.Additive]
    {ι : Type uι} {c : ComplexShape ι}
    (e : F ≅ F') (e' : G ≅ G') (α : F ⟶ G)
    (K : HomologicalComplex C c) :
    ((e.inv ≫ α ≫ e'.hom).mapHomologicalComplex c).app K =
      (coefficientComplexIso e K).inv ≫
        (α.mapHomologicalComplex c).app K ≫ (coefficientComplexIso e' K).hom := by
  ext i
  rfl

/-- The original complex map and changed coefficient bases give a commuting square. -/
@[reassoc]
theorem coefficientComplexIso_change_coefficients_hom_square
    {F' G' : C ⥤ D} [F'.Additive] [G'.Additive]
    {ι : Type uι} {c : ComplexShape ι}
    (e : F ≅ F') (e' : G ≅ G') (α : F ⟶ G)
    (K : HomologicalComplex C c) :
    (coefficientComplexIso e K).hom ≫
        ((e.inv ≫ α ≫ e'.hom).mapHomologicalComplex c).app K =
      (α.mapHomologicalComplex c).app K ≫ (coefficientComplexIso e' K).hom := by
  rw [coefficientComplexIso_change_coefficients e e' α K]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The inverse complex chart reads back the changed original coefficient map. -/
@[reassoc]
theorem coefficientComplexIso_change_coefficients_inv_square
    {F' G' : C ⥤ D} [F'.Additive] [G'.Additive]
    {ι : Type uι} {c : ComplexShape ι}
    (e : F ≅ F') (e' : G ≅ G') (α : F ⟶ G)
    (K : HomologicalComplex C c) :
    ((e.inv ≫ α ≫ e'.hom).mapHomologicalComplex c).app K ≫
        (coefficientComplexIso e' K).inv =
      (coefficientComplexIso e K).inv ≫ (α.mapHomologicalComplex c).app K := by
  rw [coefficientComplexIso_change_coefficients e e' α K]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Functor
