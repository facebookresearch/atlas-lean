/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedUpperAmplitude

/-!
# High-degree canonical coefficient and unit readers

An ordinary dimension certificate on either endpoint makes the corresponding
canonical total cohomology object zero above the original ceiling plus that
dimension. The actual derived coefficient component is then zero. The
canonical unit squares and genuine-model readers retain the same vanishing.

The original coefficient transformation can be arbitrary. Each vanishing
statement keeps its stated dimension certificate; unit compatibility alone
is not used to transfer an object bound between the coefficient functors.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC vC uD vD wC wD w uJ vJ

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

local notation "RG" =>
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- A target dimension certificate makes the actual derived coefficient
component zero in the high degree. -/
lemma totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_upper_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 :=
  (G.isZero_totalRightDerivedHomology_of_upper_bound hG K a hK n hn).eq_of_tgt _ _

/-- A source dimension certificate gives the complementary zero-source reader. -/
lemma totalRightDerivedCoefficient_homologyMap_eq_zero_of_source_upper_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 :=
  (F.isZero_totalRightDerivedHomology_of_upper_bound hF K a hK n hn).eq_of_src _ _

lemma totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_isLE
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 :=
  (G.isZero_totalRightDerivedHomology_of_isLE hG K a n hn).eq_of_tgt _ _

lemma totalRightDerivedCoefficient_homologyMap_eq_zero_of_source_isLE
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 :=
  (F.isZero_totalRightDerivedHomology_of_isLE hF K a n hn).eq_of_src _ _

/-- A chosen genuine model supplies the same target reader without choosing
another computing complex. -/
lemma totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_model
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 :=
  (G.isZero_totalRightDerivedHomology_of_model_upper_bound hG K I q hq a hK n hn).eq_of_tgt _ _

lemma totalRightDerivedCoefficient_homologyMap_eq_zero_of_source_model
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 :=
  (F.isZero_totalRightDerivedHomology_of_model_upper_bound hF K I q hq a hK n hn).eq_of_src _ _

/-- The original coefficient map followed by the target unit vanishes under
the source certificate, by the already-proved canonical unit square. -/
lemma totalRightDerivedCohomologyUnit_coefficient_precomp_eq_zero_of_source_upper_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) n ≫
      G.totalRightDerivedCohomologyUnit K n = 0 := by
  rw [totalRightDerivedCohomologyUnit_coefficient_naturality_app,
    F.totalRightDerivedCohomologyUnit_eq_zero_of_upper_bound hF K a hK n hn]
  exact zero_comp

lemma totalRightDerivedCohomologyUnit_coefficient_precomp_eq_zero_of_target_upper_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) n ≫
      G.totalRightDerivedCohomologyUnit K n = 0 := by
  rw [G.totalRightDerivedCohomologyUnit_eq_zero_of_upper_bound hG K a hK n hn]
  exact comp_zero

lemma totalRightDerivedCohomologyUnit_coefficient_postcomp_eq_zero_of_source_upper_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit K n ≫
      (DerivedCategory.homologyFunctor D n).map
        ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 := by
  rw [F.totalRightDerivedCohomologyUnit_eq_zero_of_upper_bound hF K a hK n hn]
  exact zero_comp

lemma totalRightDerivedCohomologyUnit_coefficient_postcomp_eq_zero_of_target_upper_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit K n ≫
      (DerivedCategory.homologyFunctor D n).map
        ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) = 0 := by
  rw [totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_upper_bound α hG K a hK n hn]
  exact comp_zero

/-- The actual model-side coefficient reader is zero under the target bound. -/
lemma totalRightDerivedHomologyModel_coefficient_reader_eq_zero_of_target_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
      HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) n = 0 := by
  rw [← totalRightDerivedHomologyIsoOfKInjectiveModel_coefficient α K I q hq n,
    totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_model α hG K I q hq a hK n hn]
  exact zero_comp

lemma totalRightDerivedHomologyModel_coefficient_reader_eq_zero_of_source_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
      HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) n = 0 := by
  rw [← totalRightDerivedHomologyIsoOfKInjectiveModel_coefficient α K I q hq n,
    totalRightDerivedCoefficient_homologyMap_eq_zero_of_source_model α hF K I q hq a hK n hn]
  exact zero_comp

/-- The unit followed by the actual model-side coefficient map has the same
high-degree zero value. -/
lemma totalRightDerivedCohomologyUnit_model_coefficient_eq_zero_of_target_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit K n ≫
      (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
        HomologicalComplex.homologyMap
          ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) n = 0 := by
  rw [totalRightDerivedHomologyModel_coefficient_reader_eq_zero_of_target_bound
    α hG K I q hq a hK n hn]
  exact comp_zero

lemma totalRightDerivedCohomologyUnit_model_coefficient_eq_zero_of_source_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit K n ≫
      (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
        HomologicalComplex.homologyMap
          ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) n = 0 := by
  rw [F.totalRightDerivedCohomologyUnit_eq_zero_of_model_upper_bound hF K I q hq a hK n hn]
  exact zero_comp

section Families

variable {J : Type uJ} [Category.{vJ} J]

/-- A cochain-valued diagram with an original uniform upper bound has zero
canonical cohomology-unit transformation in the high degree. -/
lemma totalRightDerivedCohomologyUnitNatTrans_whisker_eq_zero
    (F : C ⥤ D) [F.Additive] {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : J ⥤ CochainComplex C ℤ) (a : ℤ)
    (hA : ∀ (i : J) (j : ℤ), a < j → IsZero ((A.obj i).homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    whiskerLeft A (F.totalRightDerivedCohomologyUnitNatTrans n) = 0 := by
  ext i
  change F.totalRightDerivedCohomologyUnit (A.obj i) n = 0
  exact F.totalRightDerivedCohomologyUnit_eq_zero_of_upper_bound hF (A.obj i) a (hA i) n hn

lemma totalRightDerivedCohomologyUnitNatTrans_whisker_eq_zero_of_isLE
    (F : C ⥤ D) [F.Additive] {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : J ⥤ CochainComplex C ℤ) (a : ℤ) (hA : ∀ i : J, (A.obj i).IsLE a)
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    whiskerLeft A (F.totalRightDerivedCohomologyUnitNatTrans n) = 0 := by
  ext i
  letI : (A.obj i).IsLE a := hA i
  change F.totalRightDerivedCohomologyUnit (A.obj i) n = 0
  exact F.totalRightDerivedCohomologyUnit_eq_zero_of_isLE hF (A.obj i) a n hn

/-- Target dimension controls the actual coefficient transformation uniformly
over an originally bounded cochain diagram. -/
lemma totalRightDerivedCoefficient_homology_whisker_eq_zero_of_target_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (A : J ⥤ CochainComplex C ℤ) (a : ℤ)
    (hA : ∀ (i : J) (j : ℤ), a < j → IsZero ((A.obj i).homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    whiskerLeft A (whiskerLeft DerivedCategory.Q
      (whiskerRight (totalRightDerivedCoefficient α) (DerivedCategory.homologyFunctor D n))) =
      0 := by
  ext i
  change (DerivedCategory.homologyFunctor D n).map
    ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj (A.obj i))) = 0
  exact totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_upper_bound
    α hG (A.obj i) a (hA i) n hn

lemma totalRightDerivedCoefficient_homology_whisker_eq_zero_of_source_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : J ⥤ CochainComplex C ℤ) (a : ℤ)
    (hA : ∀ (i : J) (j : ℤ), a < j → IsZero ((A.obj i).homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    whiskerLeft A (whiskerLeft DerivedCategory.Q
      (whiskerRight (totalRightDerivedCoefficient α) (DerivedCategory.homologyFunctor D n))) =
      0 := by
  ext i
  change (DerivedCategory.homologyFunctor D n).map
    ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj (A.obj i))) = 0
  exact totalRightDerivedCoefficient_homologyMap_eq_zero_of_source_upper_bound
    α hF (A.obj i) a (hA i) n hn

end Families

end CategoryTheory.Functor
