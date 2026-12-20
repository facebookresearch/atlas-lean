/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedUpperCoefficientReaders

/-!
# Canonical upper bounds for shifted and truncated cochains

The actual canonical model chart carries the published shifted-model bound
from the mapped injective complex to the canonical total derived object.
The original shift convention gives the ceiling `a - s + d`.

For the original cochain `A.truncLE (-1)` shifted by two, that ceiling is
`d - 3`. An ordinary dimension-two certificate therefore makes all
nonnegative canonical cohomology targets zero. The original cohomology unit
and canonical coefficient components have the corresponding zero readers.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC vC uD vD wC wD w

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- A genuine shifted model is read by the actual canonical cohomology chart. -/
lemma isZero_totalRightDerivedHomology_shift_of_model
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (I : CochainComplex C ℤ) (q : K⟦s⟧ ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj (K⟦s⟧)))) := by
  letI : QuasiIso q := hq
  have hI : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) :=
    F.mappedInjectiveModel_shift_upper_isZero hF K a s I q n hn
  exact hI.of_iso (F.totalRightDerivedHomologyIsoOfKInjectiveModel (K⟦s⟧) I q hq n)

/-- Existing model existence discharges both injectivity conditions for the
shifted original cochain. -/
lemma isZero_totalRightDerivedHomology_shift_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj (K⟦s⟧)))) := by
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := C) (K⟦s⟧)
  letI : ∀ j : ℤ, Injective (I.X j) := hInj
  letI : I.IsKInjective := hKI
  exact F.isZero_totalRightDerivedHomology_shift_of_model hF K a s I q hq n hn

lemma totalRightDerivedCohomologyUnit_shift_eq_zero_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit (K⟦s⟧) n = 0 :=
  (F.isZero_totalRightDerivedHomology_shift_of_isLE hF K a s n hn).eq_of_tgt _ _

lemma totalRightDerivedCochainUnit_shift_homologyMap_eq_zero_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      (F.totalRightDerivedCochainUnit.app (K⟦s⟧)) = 0 :=
  (F.isZero_totalRightDerivedHomology_shift_of_isLE hF K a s n hn).eq_of_tgt _ _

/-- The bound on the original good truncation is earned by its native IsLE
instance. The result concerns the canonical derived target. -/
lemma isZero_totalRightDerivedHomology_truncLE_shift
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : CochainComplex C ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj ((A.truncLE b)⟦s⟧)))) :=
  F.isZero_totalRightDerivedHomology_shift_of_isLE hF (A.truncLE b) b s n hn

lemma totalRightDerivedCohomologyUnit_truncLE_shift_eq_zero
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : CochainComplex C ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit ((A.truncLE b)⟦s⟧) n = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_shift hF A b s n hn).eq_of_tgt _ _

lemma totalRightDerivedCochainUnit_truncLE_shift_homologyMap_eq_zero
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : CochainComplex C ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      (F.totalRightDerivedCochainUnit.app ((A.truncLE b)⟦s⟧)) = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_shift hF A b s n hn).eq_of_tgt _ _

/-- The original negative truncation and shift by two have canonical ceiling
`d - 3`, using the published specific model bound. -/
lemma isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_of_model
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A I : CochainComplex C ℤ)
    (q : (A.truncLE (-1))⟦(2 : ℤ)⟧ ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (n : ℤ) (hn : (d : ℤ) - 3 < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj ((A.truncLE (-1))⟦(2 : ℤ)⟧)))) := by
  letI : QuasiIso q := hq
  have hI : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) :=
    F.mappedInjectiveModel_truncLE_negOne_shiftTwo_isZero hF A I q n hn
  exact hI.of_iso (F.totalRightDerivedHomologyIsoOfKInjectiveModel
    ((A.truncLE (-1))⟦(2 : ℤ)⟧) I q hq n)

lemma isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : (d : ℤ) - 3 < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj ((A.truncLE (-1))⟦(2 : ℤ)⟧)))) := by
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := C)
      ((A.truncLE (-1))⟦(2 : ℤ)⟧)
  letI : ∀ j : ℤ, Injective (I.X j) := hInj
  letI : I.IsKInjective := hKI
  exact F.isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_of_model hF A I q hq n hn

/-- Dimension two gives the nonnegative-degree canonical vanishing directly
from the published specific model theorem. -/
lemma isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_nonnegative
    (hF : F.HasOrdinaryRightDerivedDimensionLE 2)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : 0 ≤ n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj ((A.truncLE (-1))⟦(2 : ℤ)⟧)))) := by
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := C)
      ((A.truncLE (-1))⟦(2 : ℤ)⟧)
  letI : ∀ j : ℤ, Injective (I.X j) := hInj
  letI : I.IsKInjective := hKI
  letI : QuasiIso q := hq
  have hI : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) :=
    F.mappedInjectiveModel_truncLE_negOne_shiftTwo_nonnegative_isZero hF A I q n hn
  exact hI.of_iso (F.totalRightDerivedHomologyIsoOfKInjectiveModel
    ((A.truncLE (-1))⟦(2 : ℤ)⟧) I q hq n)

lemma totalRightDerivedCohomologyUnit_truncLE_negOne_shiftTwo_eq_zero
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : (d : ℤ) - 3 < n) :
    F.totalRightDerivedCohomologyUnit ((A.truncLE (-1))⟦(2 : ℤ)⟧) n = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo hF A n hn).eq_of_tgt _ _

lemma totalRightDerivedCohomologyUnit_truncLE_negOne_shiftTwo_nonnegative_eq_zero
    (hF : F.HasOrdinaryRightDerivedDimensionLE 2)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : 0 ≤ n) :
    F.totalRightDerivedCohomologyUnit ((A.truncLE (-1))⟦(2 : ℤ)⟧) n = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_nonnegative hF A n hn).eq_of_tgt _ _

lemma totalRightDerivedCochainUnit_truncLE_negOne_shiftTwo_nonnegative_homologyMap_eq_zero
    (hF : F.HasOrdinaryRightDerivedDimensionLE 2)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : 0 ≤ n) :
    (DerivedCategory.homologyFunctor D n).map
      (F.totalRightDerivedCochainUnit.app ((A.truncLE (-1))⟦(2 : ℤ)⟧)) = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_nonnegative hF A n hn).eq_of_tgt _ _

section Coefficients

variable {F} {G : C ⥤ D} [G.Additive]

/-- A target ordinary dimension certificate controls the actual coefficient
component on a shifted original cochain. -/
lemma totalRightDerivedCoefficient_shift_homologyMap_eq_zero_of_target_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj (K⟦s⟧))) = 0 :=
  (G.isZero_totalRightDerivedHomology_shift_of_isLE hG K a s n hn).eq_of_tgt _ _

lemma totalRightDerivedCoefficient_shift_homologyMap_eq_zero_of_source_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj (K⟦s⟧))) = 0 :=
  (F.isZero_totalRightDerivedHomology_shift_of_isLE hF K a s n hn).eq_of_src _ _

lemma totalRightDerivedCoefficient_truncLE_shift_homologyMap_eq_zero_of_target_bound
    (α : F ⟶ G) {d : ℕ} (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (A : CochainComplex C ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj ((A.truncLE b)⟦s⟧))) = 0 :=
  (G.isZero_totalRightDerivedHomology_truncLE_shift hG A b s n hn).eq_of_tgt _ _

lemma totalRightDerivedCoefficient_truncLE_shift_homologyMap_eq_zero_of_source_bound
    (α : F ⟶ G) {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A : CochainComplex C ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj ((A.truncLE b)⟦s⟧))) = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_shift hF A b s n hn).eq_of_src _ _

lemma totalRightDerivedCoefficient_truncLE_negOne_shiftTwo_nonnegative_eq_zero_of_target_bound
    (α : F ⟶ G) (hG : G.HasOrdinaryRightDerivedDimensionLE 2)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : 0 ≤ n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app
        (DerivedCategory.Q.obj ((A.truncLE (-1))⟦(2 : ℤ)⟧))) = 0 :=
  (G.isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_nonnegative hG A n hn).eq_of_tgt _ _

lemma totalRightDerivedCoefficient_truncLE_negOne_shiftTwo_nonnegative_eq_zero_of_source_bound
    (α : F ⟶ G) (hF : F.HasOrdinaryRightDerivedDimensionLE 2)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : 0 ≤ n) :
    (DerivedCategory.homologyFunctor D n).map
      ((totalRightDerivedCoefficient α).app
        (DerivedCategory.Q.obj ((A.truncLE (-1))⟦(2 : ℤ)⟧))) = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_nonnegative hF A n hn).eq_of_src _ _

/-- The original coefficient/unit square has zero value in the concrete
nonnegative truncation-and-shift range under the source certificate. -/
lemma totalRightDerivedCohomologyUnit_truncLE_negOne_shiftTwo_coefficient_precomp_eq_zero
    (α : F ⟶ G) (hF : F.HasOrdinaryRightDerivedDimensionLE 2)
    (A : CochainComplex C ℤ) (n : ℤ) (hn : 0 ≤ n) :
    HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app
          ((A.truncLE (-1))⟦(2 : ℤ)⟧)) n ≫
      G.totalRightDerivedCohomologyUnit ((A.truncLE (-1))⟦(2 : ℤ)⟧) n = 0 := by
  rw [totalRightDerivedCohomologyUnit_coefficient_naturality_app,
    F.totalRightDerivedCohomologyUnit_truncLE_negOne_shiftTwo_nonnegative_eq_zero hF A n hn]
  exact zero_comp

end Coefficients

section Exact

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact functors have no additional canonical upper shift. -/
lemma isZero_totalRightDerivedHomology_shift_of_exact
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj (K⟦s⟧)))) := by
  apply F.isZero_totalRightDerivedHomology_shift_of_isLE
    F.hasOrdinaryRightDerivedDimensionLE_zero_of_exact K a s n
  simpa only [Nat.cast_zero, add_zero] using hn

lemma totalRightDerivedCohomologyUnit_shift_eq_zero_of_exact
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s < n) :
    F.totalRightDerivedCohomologyUnit (K⟦s⟧) n = 0 :=
  (F.isZero_totalRightDerivedHomology_shift_of_exact K a s n hn).eq_of_tgt _ _

lemma isZero_totalRightDerivedHomology_truncLE_shift_of_exact
    (A : CochainComplex C ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj ((A.truncLE b)⟦s⟧)))) := by
  apply F.isZero_totalRightDerivedHomology_truncLE_shift
    F.hasOrdinaryRightDerivedDimensionLE_zero_of_exact A b s n
  simpa only [Nat.cast_zero, add_zero] using hn

lemma totalRightDerivedCohomologyUnit_truncLE_shift_eq_zero_of_exact
    (A : CochainComplex C ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s < n) :
    F.totalRightDerivedCohomologyUnit ((A.truncLE b)⟦s⟧) n = 0 :=
  (F.isZero_totalRightDerivedHomology_truncLE_shift_of_exact A b s n hn).eq_of_tgt _ _

end Exact

end CategoryTheory.Functor
