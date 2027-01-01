/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTestsNativeAllPerfectTestsYonedaSmallEssentialImage
import MathlibExt.AlgebraicGeometry.GeometricPerfectChartSite
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CellLifting
import MathlibExt.AlgebraicGeometry.GeometricPerfectTestsNativeAllPerfectTestsYonedaReplacement

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations
open CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
open MathlibExt.CategoryTheory.DGModuleCells
open WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted

public section

namespace MathlibExtTest.AlgebraicGeometry
namespace GeometricPerfectTestsNativeAllPerfectTestsYonedaSmallEssentialImage

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))
  (U : RestrictionModel (perfectIntoQCoh O L J R S))
  (Q : CofibrantReplacement (qcohDGCategory O L J R S))

local notation "k" => LargeScalar T.ring
local notation "Perf" => perfectDGCategory O L J R S

omit [SourceTheory.{u}] in
/-- Cohomology in a degree with `u`-small cochains is `u`-small. -/
theorem small_homology {A : Type (u + 1)} [CommRing A] (K : Cochains A) (n : ℤ)
    [Small.{u} (K.X n)] : Small.{u} (K.homology n) := by
  have h₁ : Function.Injective (K.iCycles n) := (ModuleCat.mono_iff_injective _).1 inferInstance
  have h₂ : Function.Surjective (K.homologyπ n) := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have := small_of_injective h₁
  exact small_of_surjective h₂

include R in
/-- The cochains between two complexes of modules on the space are `u`-small in every degree. -/
theorem small_cochain (K K' : CochainComplex (Modules (familySpace D T.test)) ℤ) (n : ℤ) :
    Small.{u} (Cochain K K' n) := by
  obtain ⟨B, _⟩ := exists_epi_affineSourceChart R D T
  have := (grothendieckOfEpiChart R B.chart).2.locallySmall
  exact inferInstanceAs (Small.{u} (∀ t : Triplet n, K.X t.p ⟶ K'.X t.q))

/-- The representable module of a perfect complex `E`, with its generator placed in degree `m`:
its value at a perfect test `E'` is the complex `Hom(E', E)` shifted by `-m`. -/
noncomputable def representable (E : Perf) (m : ℤ) : DGDerivedModules k Perf :=
  ⟨sphere E m, sphere_cofibrant E m⟩

/-- Shifted representable modules of perfect complexes have `u`-small cohomology. -/
theorem representable_small (E : Perf) (m : ℤ) :
    HasSmallCohomology O L J R S (representable O L J R D T S E m) := by
  intro E' n
  have := small_cochain O R D T E'.obj E.obj (n + -m)
  have : Small.{u} (((representable O L J R D T S E m).obj.toEnrichedFunctor.obj (op E')).X n) :=
    this
  exact small_homology _ n

/-- Every shifted representable module of a perfect complex comes from the quasi-coherent side. -/
example (P : YonedaReplacementDiagram O L J R S U Q) (E : Perf) (m : ℤ) :
    ∃ x : Q.category, Nonempty (DGHomotopyCategory.of k (P.functor.obj x) ≅
      DGHomotopyCategory.of k (representable O L J R D T S E m)) :=
  native_all_perfect_tests_yoneda_small_essential_image O L J R D T S U Q P _
    (representable_small O L J R D T S E m)

/-- Conversely, the Yoneda replacement of every object of `Q` has `u`-small cohomology at every
perfect test, so the smallness hypothesis holds on the whole image. -/
theorem image_small (P : YonedaReplacementDiagram O L J R S U Q) (x : Q.category) :
    HasSmallCohomology O L J R S (P.functor.obj x) := by
  intro E n
  have hq := (yonedaModuleReplacement O L J R S U Q P x).trivialFibration (op E)
  have := hq.1
  have := small_cochain O R D T E.obj (Q.augmentation.obj x).obj n
  have hE : Small.{u} ((((augmentedRestrictedYoneda O L J R S U Q).obj x).toEnrichedFunctor.obj
      (op E)).homology n) := by
    change Small.{u} ((((restrictedYonedaFunctor O L J R S U).obj
      (Q.augmentation.obj x)).toEnrichedFunctor.obj (op E)).homology n)
    rw [restrictedYonedaFunctor_obj]
    have : Small.{u} (((allPerfectTestsYoneda O L J R S
      (Q.augmentation.obj x)).toEnrichedFunctor.obj (op E)).X n) := this
    exact small_homology _ n
  exact small_of_injective (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    (moduleComponent (yonedaModuleReplacement O L J R S U Q P x).augmentation (op E)) n)).1

/-- For the replacement diagram constructed in the library, every shifted representable module of a
perfect complex is isomorphic to a Yoneda replacement, which has `u`-small cohomology itself. -/
example (E : Perf) (m : ℤ) : ∃ x : Q.category,
    HasSmallCohomology O L J R S
      ((native_all_perfect_tests_yoneda_replacement O L J R D T S U Q).functor.obj x) ∧
    Nonempty (DGHomotopyCategory.of k
        ((native_all_perfect_tests_yoneda_replacement O L J R D T S U Q).functor.obj x) ≅
      DGHomotopyCategory.of k (representable O L J R D T S E m)) := by
  obtain ⟨x, hx⟩ := native_all_perfect_tests_yoneda_small_essential_image O L J R D T S U Q
    (native_all_perfect_tests_yoneda_replacement O L J R D T S U Q) _
    (representable_small O L J R D T S E m)
  exact ⟨x, image_small O L J R D T S U Q _ x, hx⟩

end GeometricPerfectTestsNativeAllPerfectTestsYonedaSmallEssentialImage
end MathlibExtTest.AlgebraicGeometry
