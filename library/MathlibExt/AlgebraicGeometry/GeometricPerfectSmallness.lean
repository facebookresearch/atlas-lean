/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectChartSite
public import Mathlib.CategoryTheory.ObjectProperty.Small
import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalIdentitySourceTransportEquivalence
import MathlibExt.Algebra.Homology.DerivedCategory.SmallBounded
import MathlibExt.CategoryTheory.Abelian.GrothendieckCategory.BoundedSizeObjects
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Essential smallness of native perfect complexes

The isomorphism classes of perfect objects of the derived category on an affine base
change of the proper source form a small type relative to the universe of the test rings.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

section Smallness

variable {A B : Type*} [Category* A] [Category* B] [Abelian A]

private theorem smallPreimage [IsGrothendieckAbelian.{u} A] [LocallySmall.{u} B]
    (F : A ⥤ B) [F.Faithful] (P : ObjectProperty B) [ObjectProperty.EssentiallySmall.{u} P] :
    ObjectProperty.EssentiallySmall.{u} (P.inverseImage F) := by
  obtain ⟨Q, hq, _, hp⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{u} P
  let I := Σ x : Subtype Q, F.obj (separator A) ⟶ x.val
  let κ := Cardinal.mk (Set (Shrink.{u} I))
  have h := IsGrothendieckAbelian.essentiallySmall_subobject_cardinality_le (C := A) κ
  refine ObjectProperty.EssentiallySmall.of_le (Q := fun M : A =>
    Cardinal.lift.{u} (Cardinal.mk (Subobject M)) ≤ Cardinal.lift κ) ?_
  intro M hm
  obtain ⟨Y, hy, ⟨e⟩⟩ := hp _ hm
  let code (f : separator A ⟶ M) := equivShrink.{u} I ⟨⟨Y, hy⟩, F.map f ≫ e.hom⟩
  have hinj : Function.Injective code := by
    intro f g hfg
    have he := (equivShrink.{u} I).injective hfg
    apply F.map_injective
    exact (cancel_mono e.hom).mp (eq_of_heq (Sigma.mk.inj he).2)
  apply Cardinal.lift_mk_le'.mpr
  refine ⟨⟨fun S => code '' {f | S.Factors f}, ?_⟩⟩
  intro S T hST
  have h' := (Set.image_injective.mpr hinj) hST
  apply Subobject.eq_of_isDetecting (isSeparator_separator A).isDetector
  intro G hG f
  rw [ObjectProperty.singleton_iff] at hG
  subst G
  exact Set.ext_iff.mp h' f

variable [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]

private def mapCohomology (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E : DerivedCategory A) (n : ℤ) :
    F.obj ((DerivedCategory.homologyFunctor A n).obj E) ≅
      (DerivedCategory.homologyFunctor B n).obj (F.mapDerivedCategory.obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let e := DerivedCategory.Q.objObjPreimageIso E
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  exact F.mapIso ((DerivedCategory.homologyFunctor A n).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app K) ≪≫
    ((K.sc n).mapHomologyIso F).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors B n).app L).symm ≪≫
    (DerivedCategory.homologyFunctor B n).mapIso
      ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e)

omit [HasDerivedCategory A] [HasDerivedCategory B] [Abelian B] in
private theorem reflectsZero (F : A ⥤ B) [F.Faithful] {M : A}
    (h : IsZero (F.obj M)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  exact h.eq_of_src _ _

end Smallness

section FiniteModules

variable (k : CommRingCat.{u})

private abbrev Index := Σ n : ℕ, Submodule k (Fin n → k)
private def modAt (i : Index k) := ModuleCat.of k ((Fin i.1 → k) ⧸ i.2)

private theorem exists_index (M : ModuleCat.{u} k) [Module.Finite k M] :
    ∃ i, Nonempty (M ≅ modAt k i) := by
  obtain ⟨n, S, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv k M
  exact ⟨⟨n, S⟩, ⟨e.toModuleIso.symm⟩⟩

private structure Window where
  i : Index k
  j : Index k
  l : Index k
  f : modAt k i ⟶ modAt k j
  g : modAt k j ⟶ modAt k l
  zero : f ≫ g = 0

private def windowHomology (w : Window k) := (ShortComplex.mk w.f w.g w.zero).homology

private theorem window (K : StrictPerfectComplex k) (n : ℤ) :
    (ObjectProperty.ofObj (windowHomology k)).isoClosure (K.complex.homology n) := by
  let T := K.complex.sc n
  have : Module.Finite k T.X₁ := K.finite ((ComplexShape.up ℤ).prev n)
  have : Module.Finite k T.X₂ := K.finite n
  have : Module.Finite k T.X₃ := K.finite ((ComplexShape.up ℤ).next n)
  obtain ⟨i, ⟨a⟩⟩ := exists_index k T.X₁
  obtain ⟨j, ⟨b⟩⟩ := exists_index k T.X₂
  obtain ⟨l, ⟨c⟩⟩ := exists_index k T.X₃
  let w : Window k := ⟨i, j, l, a.inv ≫ T.f ≫ b.hom, b.inv ≫ T.g ≫ c.hom, by simp⟩
  let e : T ≅ ShortComplex.mk w.f w.g w.zero :=
    ShortComplex.isoMk a b c (by simp [w]) (by simp [w])
  exact ⟨_, ⟨w⟩, ⟨(ShortComplex.homologyFunctor _).mapIso e⟩⟩

end FiniteModules

attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

private abbrev chartFunctor (B : AffineSourceChart X) :=
  chartModuleRestriction (R.chart X B.chart) ⋙
    etaleModulePullback (L.ringed (eqToHom B.scheme_eq.symm))

private def chartCohomology (B : AffineSourceChart X) (E : Derived X) (n : ℤ)
    (K : StrictPerfectComplex B.ring)
    (e : (affineChartRestriction O L R B).obj E ≅ associatedEtaleDerived (J B.ring) K.complex) :
    (chartFunctor O L R B).obj ((DerivedCategory.homologyFunctor _ n).obj E) ≅
      (J B.ring).functor.obj (K.complex.homology n) := by
  let f := eqToHom B.scheme_eq.symm
  let := rawPullback_equivalence O L f
  let D := chartDerivedRestriction (R.chart X B.chart)
  let G := etaleModulePullback (L.ringed f)
  exact G.mapIso (mapCohomology (chartModuleRestriction (R.chart X B.chart)) E n) ≪≫
    mapCohomology G (D.obj E) n ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso
      (((derivedIso O L f).app (D.obj E)).symm ≪≫ e) ≪≫
    (DerivedCategory.homologyFunctorFactors (EtaleModules O (Spec B.ring)) n).app
      (associatedEtaleComplex.{u} (J B.ring) K.complex) ≪≫
    (K.complex.sc n).mapHomologyIso (J B.ring).functor

private theorem smallFromChart (B : AffineSourceChart X) [Epi B.chart.map] :
    ObjectProperty.EssentiallySmall.{u} (fun E : Derived X => IsSourcePerfect O L J R E) := by
  obtain ⟨hr, hg⟩ := grothendieckOfEpiChart R B.chart
  have hs : IsGrothendieckAbelian.{u} (Sheaf (Spec B.ring).smallEtaleTopology AddCommGrpCat.{u}) :=
    inferInstance
  have := hs.locallySmall
  have : LocallySmall.{u} (EtaleModules O (Spec B.ring)) :=
    locallySmall_of_faithful (SheafOfModules.toSheaf (etaleStructureRing O (Spec B.ring)))
  have := rawPullback_equivalence O L (eqToHom B.scheme_eq.symm)
  let F := chartFunctor O L R B
  let P := (ObjectProperty.ofObj (windowHomology B.ring)).isoClosure.map (J B.ring).functor
  have := smallPreimage.{u} F P
  have := DerivedCategory.essentiallySmall_bounded_homology.{u} (P.inverseImage F)
  refine ObjectProperty.EssentiallySmall.of_le.{u} (Q := fun E : Derived X => ∃ a b : ℤ,
    E.IsGE a ∧ E.IsLE b ∧ ∀ n, (P.inverseImage F) ((DerivedCategory.homologyFunctor _ n).obj E)) ?_
  intro E hE
  obtain ⟨K, ⟨e⟩⟩ := hE B
  have hz (n : ℤ) (hn : n < K.lower ∨ K.upper < n) :
      IsZero ((DerivedCategory.homologyFunctor _ n).obj E) := by
    have hk : IsZero (K.complex.homology n) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
        ((K.complex.sc n).exact_of_isZero_X₂ (K.outside n hn))
    exact reflectsZero F (((J B.ring).functor.map_isZero hk).of_iso
      (chartCohomology O L J R B E n K e))
  exact ⟨K.lower, K.upper, (DerivedCategory.isGE_iff _ _).mpr (fun n hn => hz n (.inl hn)),
    (DerivedCategory.isLE_iff _ _).mpr (fun n hn => hz n (.inr hn)),
    fun n => ⟨_, window B.ring K n, ⟨(chartCohomology O L J R B E n K e).symm⟩⟩⟩

/-- Fix a proper, flat, locally finitely presented family of algebraic spaces, an affine base
change and the native étale sites, pullbacks, associated-module functors and chart restrictions.
The derived objects on this base change whose restrictions on every affine étale chart admit
bounded finite-projective presentations form an essentially small class relative to the
universe of the chart rings. -/
public theorem essentiallySmall_sourcePerfect (D : ProperSpaceSituation.{u})
    (T : AffineProperFamily D) :
    ObjectProperty.EssentiallySmall.{u}
      (fun E : Derived (familySpace D T.test) => IsSourcePerfect O L J R E) := by
  obtain ⟨B, _⟩ := exists_epi_affineSourceChart R D T
  exact smallFromChart O L J R B

end MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
