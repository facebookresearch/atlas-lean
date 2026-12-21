/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.RightDerivedCoefficientIsoCoherence
public import MathlibExt.CategoryTheory.Abelian.RightDerivedZeroCoefficientFaithfulness

/-!
# Degree-zero units and ordinary coefficient isomorphism charts

The existing resolution-computed coefficient isomorphism respects the native
ordinary degree-zero unit. Its complex chart also respects the actual
cycle-valued resolution unit, and the native homology model computes the same
square.

For additive left-exact functors, canonical degree-zero normalization reads the
chart back as the original coefficient isomorphism. Finite-limit preservation
is used only in this normalization interface.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The coefficient chart hom respects the actual native ordinary unit. -/
@[reassoc]
theorem rightDerivedCoefficientIso_zero_unit_hom
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    e.hom.app X ≫ G.toRightDerivedZero.app X =
      F.toRightDerivedZero.app X ≫ (rightDerivedCoefficientIso e I 0).hom := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  exact NatTrans.toRightDerivedZero_coefficient_naturality_app e.hom X

/-- The inverse chart respects the inverse original coefficients and the same unit. -/
@[reassoc]
theorem rightDerivedCoefficientIso_zero_unit_inv
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    e.inv.app X ≫ F.toRightDerivedZero.app X =
      G.toRightDerivedZero.app X ≫ (rightDerivedCoefficientIso e I 0).inv := by
  rw [rightDerivedCoefficientIso_inv_eq_rightDerived_app]
  exact NatTrans.toRightDerivedZero_coefficient_naturality_app e.inv X

/-- The original coefficient complex chart respects the cycle-valued resolution unit. -/
@[reassoc]
theorem coefficientComplexIso_zero_unit_cycles_hom
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    e.hom.app X ≫ I.toRightDerivedZero' G =
      I.toRightDerivedZero' F ≫
        HomologicalComplex.cyclesMap (coefficientComplexIso e I.cocomplex).hom 0 := by
  rw [coefficientComplexIso_hom_eq_mapHomologicalComplex]
  exact I.toRightDerivedZero'_coefficient_naturality e.hom

/-- The inverse coefficient complex chart has the inverse resolution-unit square. -/
@[reassoc]
theorem coefficientComplexIso_zero_unit_cycles_inv
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    e.inv.app X ≫ I.toRightDerivedZero' F =
      I.toRightDerivedZero' G ≫
        HomologicalComplex.cyclesMap (coefficientComplexIso e I.cocomplex).inv 0 := by
  rw [coefficientComplexIso_inv_eq_mapHomologicalComplex]
  exact I.toRightDerivedZero'_coefficient_naturality e.inv

/-- The native unit and the actual coefficient chart have their common homology model. -/
@[reassoc]
theorem rightDerivedCoefficientIso_zero_unit_model_hom
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    e.hom.app X ≫ G.toRightDerivedZero.app X ≫ (I.isoRightDerivedObj G 0).hom =
      F.toRightDerivedZero.app X ≫ (I.isoRightDerivedObj F 0).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).map
          (coefficientComplexIso e I.cocomplex).hom := by
  have hu := rightDerivedCoefficientIso_zero_unit_hom e I
  have hm := rightDerivedCoefficientIso_hom_comp_model_hom e I 0
  calc
    _ = (e.hom.app X ≫ G.toRightDerivedZero.app X) ≫ (I.isoRightDerivedObj G 0).hom :=
      (Category.assoc _ _ _).symm
    _ = (F.toRightDerivedZero.app X ≫ (rightDerivedCoefficientIso e I 0).hom) ≫
        (I.isoRightDerivedObj G 0).hom := by rw [hu]
    _ = F.toRightDerivedZero.app X ≫
        ((rightDerivedCoefficientIso e I 0).hom ≫ (I.isoRightDerivedObj G 0).hom) :=
      Category.assoc _ _ _
    _ = _ := by rw [hm]

/-- The inverse native unit square has the same inverse model computation. -/
@[reassoc]
theorem rightDerivedCoefficientIso_zero_unit_model_inv
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    e.inv.app X ≫ F.toRightDerivedZero.app X ≫ (I.isoRightDerivedObj F 0).hom =
      G.toRightDerivedZero.app X ≫ (I.isoRightDerivedObj G 0).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).map
          (coefficientComplexIso e I.cocomplex).inv := by
  have hu := rightDerivedCoefficientIso_zero_unit_inv e I
  have hm := rightDerivedCoefficientIso_inv_comp_model_hom e I 0
  calc
    _ = (e.inv.app X ≫ F.toRightDerivedZero.app X) ≫ (I.isoRightDerivedObj F 0).hom :=
      (Category.assoc _ _ _).symm
    _ = (G.toRightDerivedZero.app X ≫ (rightDerivedCoefficientIso e I 0).inv) ≫
        (I.isoRightDerivedObj F 0).hom := by rw [hu]
    _ = G.toRightDerivedZero.app X ≫
        ((rightDerivedCoefficientIso e I 0).inv ≫ (I.isoRightDerivedObj F 0).hom) :=
      Category.assoc _ _ _
    _ = _ := by rw [hm]

section Normalization

variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- Native degree-zero normalization reads back the original coefficient chart hom. -/
@[reassoc]
theorem rightDerivedCoefficientIso_zero_normalized_hom
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    (rightDerivedCoefficientIso e I 0).hom ≫ G.rightDerivedZeroIsoSelf.hom.app X =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ e.hom.app X := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  exact NatTrans.rightDerivedZeroIsoSelf_coefficient_naturality_app e.hom X

/-- The normalized inverse chart is the original inverse coefficient map. -/
@[reassoc]
theorem rightDerivedCoefficientIso_zero_normalized_inv
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    (rightDerivedCoefficientIso e I 0).inv ≫ F.rightDerivedZeroIsoSelf.hom.app X =
      G.rightDerivedZeroIsoSelf.hom.app X ≫ e.inv.app X := by
  rw [rightDerivedCoefficientIso_inv_eq_rightDerived_app]
  exact NatTrans.rightDerivedZeroIsoSelf_coefficient_naturality_app e.inv X

/-- The normalization square is equality of the actual objectwise isomorphisms. -/
theorem rightDerivedCoefficientIso_zero_normalization
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    rightDerivedCoefficientIso e I 0 ≪≫ G.rightDerivedZeroIsoSelf.app X =
      F.rightDerivedZeroIsoSelf.app X ≪≫ e.app X := by
  apply Iso.ext
  exact rightDerivedCoefficientIso_zero_normalized_hom e I

/-- The native normalized object isomorphisms conjugate the original coefficient chart. -/
theorem rightDerivedCoefficientIso_zero_eq_normalized_original
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    rightDerivedCoefficientIso e I 0 =
      F.rightDerivedZeroIsoSelf.app X ≪≫ e.app X ≪≫
        (G.rightDerivedZeroIsoSelf.app X).symm := by
  apply Iso.ext
  change (rightDerivedCoefficientIso e I 0).hom =
    F.rightDerivedZeroIsoSelf.hom.app X ≫ e.hom.app X ≫
      G.rightDerivedZeroIsoSelf.inv.app X
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  exact congrArg (fun α => α.app X) (NatTrans.ordinaryZeroCoefficient_conjugate e.hom)

/-- Reading the normalized coefficient chart hom back returns the original hom. -/
theorem rightDerivedCoefficientIso_zero_readback_hom
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    F.rightDerivedZeroIsoSelf.inv.app X ≫ (rightDerivedCoefficientIso e I 0).hom ≫
        G.rightDerivedZeroIsoSelf.hom.app X = e.hom.app X := by
  let uF := F.rightDerivedZeroIsoSelf.app X
  let uG := G.rightDerivedZeroIsoSelf.app X
  have h := rightDerivedCoefficientIso_zero_normalized_hom e I
  change uF.inv ≫ (rightDerivedCoefficientIso e I 0).hom ≫ uG.hom = e.hom.app X
  rw [h]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The same normalized readback recovers the original inverse coefficient map. -/
theorem rightDerivedCoefficientIso_zero_readback_inv
    (e : F ≅ G) {X : C} (I : InjectiveResolution X) :
    G.rightDerivedZeroIsoSelf.inv.app X ≫ (rightDerivedCoefficientIso e I 0).inv ≫
        F.rightDerivedZeroIsoSelf.hom.app X = e.inv.app X := by
  let uF := F.rightDerivedZeroIsoSelf.app X
  let uG := G.rightDerivedZeroIsoSelf.app X
  have h := rightDerivedCoefficientIso_zero_normalized_inv e I
  change uG.inv ≫ (rightDerivedCoefficientIso e I 0).inv ≫ uF.hom = e.inv.app X
  rw [h]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end Normalization

end CategoryTheory.Functor
