/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedCohomologyUnit
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.ShiftedModels
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.CoefficientTransport
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Ordinary dimension bounds for the canonical total derived functor

The published ordinary dimension bound controls the mapped homology of a
termwise-injective complex. A genuine K-injective model and the actual
canonical cohomology chart carry that bound to the canonical total derived
object. The existing model constructor supplies both kinds of injectivity,
so the resulting upper bound applies to every cohomologically bounded-above
cochain complex.

The conclusion is conditional on the original ordinary dimension certificate.
It does not make the cochain unit invertible or assert acyclicity of the
original termwise image.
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

/-- The published mapped-model bound, read through the actual canonical
K-injective cohomology chart. -/
lemma isZero_totalRightDerivedHomology_of_model_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K))) := by
  letI : QuasiIso q := hq
  have hI : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) :=
    F.mappedInjectiveModel_upper_isZero hF K I q a hK n hn
  exact hI.of_iso (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n)

/-- The existing stronger model constructor discharges the model inputs while
retaining the original cohomological ceiling and ordinary dimension. -/
lemma isZero_totalRightDerivedHomology_of_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K))) := by
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := C) K
  letI : ∀ j : ℤ, Injective (I.X j) := hInj
  letI : I.IsKInjective := hKI
  exact F.isZero_totalRightDerivedHomology_of_model_upper_bound hF K I q hq a hK n hn

/-- The native `IsLE` condition is the original cohomological upper bound. -/
lemma isZero_totalRightDerivedHomology_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K))) :=
  F.isZero_totalRightDerivedHomology_of_upper_bound hF K a
    (fun j hj => K.isZero_of_isLE a j hj) n hn

/-- An original cohomology unit has zero high-degree target on a genuine
computing model. No invertibility of the unit is assumed. -/
lemma totalRightDerivedCohomologyUnit_eq_zero_of_model_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit K n = 0 :=
  (F.isZero_totalRightDerivedHomology_of_model_upper_bound hF K I q hq a hK n hn).eq_of_tgt _ _

/-- Model existence earns the same zero statement for the actual cohomology unit. -/
lemma totalRightDerivedCohomologyUnit_eq_zero_of_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit K n = 0 :=
  (F.isZero_totalRightDerivedHomology_of_upper_bound hF K a hK n hn).eq_of_tgt _ _

lemma totalRightDerivedCohomologyUnit_eq_zero_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit K n = 0 :=
  (F.isZero_totalRightDerivedHomology_of_isLE hF K a n hn).eq_of_tgt _ _

/-- The homology image of the unnormalized canonical cochain unit also has
zero target above the same bound. -/
lemma totalRightDerivedCochainUnit_homologyMap_eq_zero_of_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map (F.totalRightDerivedCochainUnit.app K) = 0 :=
  (F.isZero_totalRightDerivedHomology_of_upper_bound hF K a hK n hn).eq_of_tgt _ _

lemma totalRightDerivedCochainUnit_homologyMap_eq_zero_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor D n).map (F.totalRightDerivedCochainUnit.app K) = 0 :=
  (F.isZero_totalRightDerivedHomology_of_isLE hF K a n hn).eq_of_tgt _ _

/-- The original mapped model morphism is the high-degree zero reader of the
actual canonical unit. This equality uses the constructed chart. -/
lemma mappedInjectiveModel_homologyMap_eq_zero_of_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) n = 0 := by
  rw [← F.totalRightDerivedCohomologyUnit_comp_model K I q hq n,
    F.totalRightDerivedCohomologyUnit_eq_zero_of_model_upper_bound hF K I q hq a hK n hn]
  exact zero_comp

section Plus

/-- The existing native bounded-to-total comparison carries the same bound to
bounded-below derived homology. -/
lemma isZero_rightDerivedFunctorPlusHomology_of_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus C) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))) := by
  let e : (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) ≅
      (DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K.obj)) :=
    (DerivedCategory.homologyFunctor D n).mapIso
      (F.rightDerivedFunctorPlusTotalIso.app (DerivedCategory.Plus.Q.obj K))
  exact (F.isZero_totalRightDerivedHomology_of_upper_bound hF K.obj a hK n hn).of_iso e

lemma isZero_rightDerivedFunctorPlusHomology_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus C) (a : ℤ) [K.obj.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))) :=
  F.isZero_rightDerivedFunctorPlusHomology_of_upper_bound hF K a
    (fun j hj => K.obj.isZero_of_isLE a j hj) n hn

/-- The original bounded derived unit has zero high-degree homology image.
This concerns the actual unit, not an input comparison chosen to vanish. -/
lemma rightDerivedFunctorPlusUnit_homologyMap_eq_zero_of_upper_bound
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus C) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlusUnit.app K) = 0 :=
  (F.isZero_rightDerivedFunctorPlusHomology_of_upper_bound hF K a hK n hn).eq_of_tgt _ _

lemma rightDerivedFunctorPlusUnit_homologyMap_eq_zero_of_isLE
    {d : ℕ} (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus C) (a : ℤ) [K.obj.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlusUnit.app K) = 0 :=
  (F.isZero_rightDerivedFunctorPlusHomology_of_isLE hF K a n hn).eq_of_tgt _ _

end Plus

section Exact

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exactness earns dimension zero through the published ordinary theorem;
the canonical total functor therefore adds no cohomological upper shift. -/
lemma isZero_totalRightDerivedHomology_of_exact_upper_bound
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K))) := by
  apply F.isZero_totalRightDerivedHomology_of_upper_bound
    F.hasOrdinaryRightDerivedDimensionLE_zero_of_exact K a hK n
  simpa only [Nat.cast_zero, add_zero] using hn

lemma isZero_totalRightDerivedHomology_of_exact_isLE
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a < n) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K))) :=
  F.isZero_totalRightDerivedHomology_of_exact_upper_bound K a
    (fun j hj => K.isZero_of_isLE a j hj) n hn

lemma totalRightDerivedCohomologyUnit_eq_zero_of_exact_upper_bound
    (K : CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a < n) :
    F.totalRightDerivedCohomologyUnit K n = 0 :=
  (F.isZero_totalRightDerivedHomology_of_exact_upper_bound K a hK n hn).eq_of_tgt _ _

lemma totalRightDerivedCohomologyUnit_eq_zero_of_exact_isLE
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a < n) :
    F.totalRightDerivedCohomologyUnit K n = 0 :=
  (F.isZero_totalRightDerivedHomology_of_exact_isLE K a n hn).eq_of_tgt _ _

lemma rightDerivedFunctorPlusUnit_homologyMap_eq_zero_of_exact_upper_bound
    (K : CochainComplex.Plus C) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a < n) :
    (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlusUnit.app K) = 0 := by
  apply F.rightDerivedFunctorPlusUnit_homologyMap_eq_zero_of_upper_bound
    F.hasOrdinaryRightDerivedDimensionLE_zero_of_exact K a hK n
  simpa only [Nat.cast_zero, add_zero] using hn

end Exact

end CategoryTheory.Functor
