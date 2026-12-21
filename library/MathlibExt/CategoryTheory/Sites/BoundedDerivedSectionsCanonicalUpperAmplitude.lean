/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedShiftedUpperAmplitude
public import MathlibExt.CategoryTheory.Sites.BoundedDerivedSectionsCoefficientUnit

/-!
# Finite ordinary dimension and the original bounded sections unit

An original ordinary dimension certificate for global sections bounds the
cohomology of the actual canonical total derived sections object. The existing
bounded comparison gives the same bound for bounded derived sections, and the
original termwise-to-total and cohomology-unit maps have zero high-degree
readers.

The native small-site context supplies the actual sheafification, global
sections and Grothendieck sheaf source. Finite ordinary dimension is an
additional explicit certificate; it is not inferred from these site
hypotheses. The shifted and truncated consumers retain their original
cochain inputs and the canonical computing maps.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SmallSiteDerivedSections

open Limits

universe uC vC uA vA wS wA uB vB

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- The general canonical cohomology unit specializes to the original bounded
sections unit through its already-proved cochain formula. -/
lemma termwiseCohomologyUnit_eq_canonical_cohomologyUnit
    (K : CochainComplex.Plus (Sheaf J A)) (n : ℤ) :
    termwiseCohomologyUnit J A K n =
      (globalSections J A).totalRightDerivedCohomologyUnit K.obj n := by
  change (DerivedCategory.homologyFunctorFactors A n).inv.app
        (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫
      (DerivedCategory.homologyFunctor A n).map ((termwiseToTotal J A).app K) =
    (DerivedCategory.homologyFunctorFactors A n).inv.app
        (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫
      (DerivedCategory.homologyFunctor A n).map
        ((globalSections J A).totalRightDerivedCochainUnit.app K.obj)
  rw [termwiseToTotal_eq_canonical_cochainUnit]

/-- The actual model chart reads the original bounded sections unit as the
mapped quasi-isomorphism on homology. -/
@[reassoc]
lemma termwiseCohomologyUnit_comp_canonical_homology_model
    (K : CochainComplex.Plus (Sheaf J A)) (I : CochainComplex (Sheaf J A) ℤ)
    (q : K.obj ⟶ I) (hq : QuasiIso q) [I.IsKInjective] (n : ℤ) :
    termwiseCohomologyUnit J A K n ≫
        ((globalSections J A).totalRightDerivedHomologyIsoOfKInjectiveModel K.obj I q hq n).hom =
      HomologicalComplex.homologyMap
        (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map q) n := by
  rw [termwiseCohomologyUnit_eq_canonical_cohomologyUnit]
  exact (globalSections J A).totalRightDerivedCohomologyUnit_comp_model K.obj I q hq n

/-- A genuine model carries the original ordinary Γ-dimension bound to the
actual total derived sections object. -/
lemma isZero_totalDerivedSectionsHomology_of_model_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex (Sheaf J A) ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((totalDerivedSections J A).obj (DerivedCategory.Q.obj K))) :=
  (globalSections J A).isZero_totalRightDerivedHomology_of_model_upper_bound
    hΓ K I q hq a hK n hn

lemma isZero_totalDerivedSectionsHomology_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex (Sheaf J A) ℤ) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((totalDerivedSections J A).obj (DerivedCategory.Q.obj K))) :=
  (globalSections J A).isZero_totalRightDerivedHomology_of_upper_bound hΓ K a hK n hn

lemma isZero_totalDerivedSectionsHomology_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex (Sheaf J A) ℤ) (a : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((totalDerivedSections J A).obj (DerivedCategory.Q.obj K))) :=
  (globalSections J A).isZero_totalRightDerivedHomology_of_isLE hΓ K a n hn

/-- The original bounded total hypercohomology target has the same upper bound. -/
lemma isZero_hypercohomologyTotal_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((hypercohomologyTotal J A n).obj (DerivedCategory.Plus.Q.obj K)) := by
  change IsZero ((DerivedCategory.homologyFunctor A n).obj
    ((totalDerivedSections J A).obj (DerivedCategory.Q.obj K.obj)))
  exact isZero_totalDerivedSectionsHomology_of_upper_bound J A hΓ K.obj a hK n hn

lemma isZero_hypercohomologyTotal_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ) [K.obj.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((hypercohomologyTotal J A n).obj (DerivedCategory.Plus.Q.obj K)) :=
  isZero_hypercohomologyTotal_of_upper_bound J A hΓ K a
    (fun j hj => K.obj.isZero_of_isLE a j hj) n hn

/-- The actual bounded comparison, not an assumed isomorphism, transports the
upper bound to bounded derived sections. -/
lemma isZero_hypercohomologyPlus_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((hypercohomologyPlus J A n).obj (DerivedCategory.Plus.Q.obj K)) :=
  (isZero_hypercohomologyTotal_of_upper_bound J A hΓ K a hK n hn).of_iso
    ((hypercohomologyComparison J A n).app (DerivedCategory.Plus.Q.obj K))

lemma isZero_hypercohomologyPlus_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ) [K.obj.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((hypercohomologyPlus J A n).obj (DerivedCategory.Plus.Q.obj K)) :=
  isZero_hypercohomologyPlus_of_upper_bound J A hΓ K a
    (fun j hj => K.obj.isZero_of_isLE a j hj) n hn

/-- The original termwise cohomology unit has its earned zero high-degree target. -/
lemma termwiseCohomologyUnit_eq_zero_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    termwiseCohomologyUnit J A K n = 0 :=
  (isZero_hypercohomologyTotal_of_upper_bound J A hΓ K a hK n hn).eq_of_tgt _ _

lemma termwiseCohomologyUnit_eq_zero_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ) [K.obj.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    termwiseCohomologyUnit J A K n = 0 :=
  (isZero_hypercohomologyTotal_of_isLE J A hΓ K a n hn).eq_of_tgt _ _

lemma termwiseCohomologyUnit_eq_zero_of_model_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (I : CochainComplex (Sheaf J A) ℤ)
    (q : K.obj ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    termwiseCohomologyUnit J A K n = 0 := by
  rw [termwiseCohomologyUnit_eq_canonical_cohomologyUnit]
  exact (globalSections J A).totalRightDerivedCohomologyUnit_eq_zero_of_model_upper_bound
    hΓ K.obj I q hq a hK n hn

/-- The actual termwise-to-total cochain unit has zero high-degree homology image. -/
lemma termwiseToTotal_homologyMap_eq_zero_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor A n).map ((termwiseToTotal J A).app K) = 0 := by
  rw [termwiseToTotal_eq_canonical_cochainUnit]
  exact (globalSections J A).totalRightDerivedCochainUnit_homologyMap_eq_zero_of_upper_bound
    hΓ K.obj a hK n hn

lemma termwiseToTotal_homologyMap_eq_zero_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ) [K.obj.IsLE a]
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor A n).map ((termwiseToTotal J A).app K) = 0 :=
  termwiseToTotal_homologyMap_eq_zero_of_upper_bound J A hΓ K a
    (fun j hj => K.obj.isZero_of_isLE a j hj) n hn

lemma boundedDerivedSectionsUnit_homologyMap_eq_zero_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.Plus.homologyFunctor A n).map
      ((globalSections J A).rightDerivedFunctorPlusUnit.app K) = 0 :=
  (globalSections J A).rightDerivedFunctorPlusUnit_homologyMap_eq_zero_of_upper_bound
    hΓ K a hK n hn

/-- Both directions of the existing bounded comparison have zero high-degree
component, as maps between their actual zero targets. -/
lemma hypercohomologyComparison_hom_eq_zero_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (hypercohomologyComparison J A n).hom.app (DerivedCategory.Plus.Q.obj K) = 0 :=
  (isZero_hypercohomologyTotal_of_upper_bound J A hΓ K a hK n hn).eq_of_tgt _ _

lemma hypercohomologyComparison_inv_eq_zero_of_upper_bound
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (hypercohomologyComparison J A n).inv.app (DerivedCategory.Plus.Q.obj K) = 0 :=
  (isZero_hypercohomologyPlus_of_upper_bound J A hΓ K a hK n hn).eq_of_tgt _ _

section Coefficients

/-- The native canonical coefficient component has the same high-degree zero reader. -/
lemma totalDerivedSectionsCoefficient_homologyMap_eq_zero_of_upper_bound
    (α : globalSections J A ⟶ globalSections J A)
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    (DerivedCategory.homologyFunctor A n).map
      ((Functor.totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K.obj)) = 0 :=
  Functor.totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_upper_bound
    α hΓ K.obj a hK n hn

lemma termwiseCohomologyUnit_coefficient_precomp_eq_zero_of_upper_bound
    (α : globalSections J A ⟶ globalSections J A)
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    HomologicalComplex.homologyMap ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K.obj) n ≫
      termwiseCohomologyUnit J A K n = 0 := by
  rw [termwiseCohomologyUnit_eq_zero_of_upper_bound J A hΓ K a hK n hn]
  exact comp_zero

lemma termwiseCohomologyUnit_coefficient_postcomp_eq_zero_of_upper_bound
    (α : globalSections J A ⟶ globalSections J A)
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex.Plus (Sheaf J A)) (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.obj.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    termwiseCohomologyUnit J A K n ≫ (DerivedCategory.homologyFunctor A n).map
      ((Functor.totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K.obj)) = 0 := by
  rw [termwiseCohomologyUnit_eq_zero_of_upper_bound J A hΓ K a hK n hn]
  exact zero_comp

end Coefficients

section ShiftsAndTruncations

lemma isZero_totalDerivedSectionsHomology_shift_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex (Sheaf J A) ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((totalDerivedSections J A).obj (DerivedCategory.Q.obj (K⟦s⟧)))) :=
  (globalSections J A).isZero_totalRightDerivedHomology_shift_of_isLE hΓ K a s n hn

lemma totalDerivedSectionsCohomologyUnit_shift_eq_zero_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex (Sheaf J A) ℤ) (a s : ℤ) [K.IsLE a]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    (globalSections J A).totalRightDerivedCohomologyUnit (K⟦s⟧) n = 0 :=
  (globalSections J A).totalRightDerivedCohomologyUnit_shift_eq_zero_of_isLE hΓ K a s n hn

lemma isZero_totalDerivedSectionsHomology_truncLE_shift
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex (Sheaf J A) ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s + (d : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((totalDerivedSections J A).obj (DerivedCategory.Q.obj ((K.truncLE b)⟦s⟧)))) :=
  (globalSections J A).isZero_totalRightDerivedHomology_truncLE_shift hΓ K b s n hn

lemma totalDerivedSectionsCohomologyUnit_truncLE_shift_eq_zero
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex (Sheaf J A) ℤ) (b s : ℤ)
    (n : ℤ) (hn : b - s + (d : ℤ) < n) :
    (globalSections J A).totalRightDerivedCohomologyUnit ((K.truncLE b)⟦s⟧) n = 0 :=
  (globalSections J A).totalRightDerivedCohomologyUnit_truncLE_shift_eq_zero hΓ K b s n hn

/-- In dimension two, the actual negative truncation shifted by two has zero
nonnegative total sections cohomology. Negative cohomology is not asserted zero. -/
lemma isZero_totalDerivedSectionsHomology_truncLE_negOne_shiftTwo_nonnegative
    (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE 2)
    (K : CochainComplex (Sheaf J A) ℤ) (n : ℤ) (hn : 0 ≤ n) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((totalDerivedSections J A).obj
        (DerivedCategory.Q.obj ((K.truncLE (-1))⟦(2 : ℤ)⟧)))) :=
  (globalSections J A).isZero_totalRightDerivedHomology_truncLE_negOne_shiftTwo_nonnegative
    hΓ K n hn

lemma totalDerivedSectionsCohomologyUnit_truncLE_negOne_shiftTwo_nonnegative_eq_zero
    (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE 2)
    (K : CochainComplex (Sheaf J A) ℤ) (n : ℤ) (hn : 0 ≤ n) :
    (globalSections J A).totalRightDerivedCohomologyUnit
      ((K.truncLE (-1))⟦(2 : ℤ)⟧) n = 0 :=
  (globalSections J A).totalRightDerivedCohomologyUnit_truncLE_negOne_shiftTwo_nonnegative_eq_zero
    hΓ K n hn

/-- A bounded original cochain supplies the same concrete consumer through
its underlying cochain, without inventing a Plus truncation wrapper. -/
lemma boundedSections_truncLE_negOne_shiftTwo_nonnegative_isZero
    (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE 2)
    (K : CochainComplex.Plus (Sheaf J A)) (n : ℤ) (hn : 0 ≤ n) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((totalDerivedSections J A).obj
        (DerivedCategory.Q.obj ((K.obj.truncLE (-1))⟦(2 : ℤ)⟧)))) :=
  isZero_totalDerivedSectionsHomology_truncLE_negOne_shiftTwo_nonnegative J A hΓ K.obj n hn

lemma totalDerivedSectionsCoefficient_truncLE_negOne_shiftTwo_nonnegative_eq_zero
    (α : globalSections J A ⟶ globalSections J A)
    (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE 2)
    (K : CochainComplex (Sheaf J A) ℤ) (n : ℤ) (hn : 0 ≤ n) :
    (DerivedCategory.homologyFunctor A n).map
      ((Functor.totalRightDerivedCoefficient α).app
        (DerivedCategory.Q.obj ((K.truncLE (-1))⟦(2 : ℤ)⟧))) = 0 :=
  Functor.totalRightDerivedCoefficient_truncLE_negOne_shiftTwo_nonnegative_eq_zero_of_target_bound
    α hΓ K n hn

lemma totalDerivedSectionsCoefficientUnit_truncLE_negOne_shiftTwo_nonnegative_eq_zero
    (α : globalSections J A ⟶ globalSections J A)
    (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE 2)
    (K : CochainComplex (Sheaf J A) ℤ) (n : ℤ) (hn : 0 ≤ n) :
    HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app
          ((K.truncLE (-1))⟦(2 : ℤ)⟧)) n ≫
      (globalSections J A).totalRightDerivedCohomologyUnit
        ((K.truncLE (-1))⟦(2 : ℤ)⟧) n = 0 :=
  Functor.totalRightDerivedCohomologyUnit_truncLE_negOne_shiftTwo_coefficient_precomp_eq_zero
    α hΓ K n hn

end ShiftsAndTruncations

section Families

variable {B : Type uB} [Category.{vB} B]

/-- A cochain-valued family of sheaves with an original uniform upper bound
has a zero canonical sections-unit transformation in the high degree. -/
lemma totalDerivedSectionsCohomologyUnit_family_eq_zero
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : B ⥤ CochainComplex (Sheaf J A) ℤ) (a : ℤ)
    (hK : ∀ (b : B) (j : ℤ), a < j → IsZero ((K.obj b).homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    whiskerLeft K ((globalSections J A).totalRightDerivedCohomologyUnitNatTrans n) = 0 :=
  Functor.totalRightDerivedCohomologyUnitNatTrans_whisker_eq_zero
    (globalSections J A) hΓ K a hK n hn

lemma totalDerivedSectionsCohomologyUnit_family_eq_zero_of_isLE
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : B ⥤ CochainComplex (Sheaf J A) ℤ) (a : ℤ)
    (hK : ∀ b : B, (K.obj b).IsLE a)
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    whiskerLeft K ((globalSections J A).totalRightDerivedCohomologyUnitNatTrans n) = 0 :=
  Functor.totalRightDerivedCohomologyUnitNatTrans_whisker_eq_zero_of_isLE
    (globalSections J A) hΓ K a hK n hn

lemma totalDerivedSectionsCoefficient_family_eq_zero
    (α : globalSections J A ⟶ globalSections J A)
    {d : ℕ} (hΓ : (globalSections J A).HasOrdinaryRightDerivedDimensionLE d)
    (K : B ⥤ CochainComplex (Sheaf J A) ℤ) (a : ℤ)
    (hK : ∀ (b : B) (j : ℤ), a < j → IsZero ((K.obj b).homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    whiskerLeft K (whiskerLeft DerivedCategory.Q
      (whiskerRight (Functor.totalRightDerivedCoefficient α)
        (DerivedCategory.homologyFunctor A n))) = 0 :=
  Functor.totalRightDerivedCoefficient_homology_whisker_eq_zero_of_target_bound
    α hΓ K a hK n hn

end Families

end CategoryTheory.SmallSiteDerivedSections
