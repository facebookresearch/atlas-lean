/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceFamilyPerfectTensor
import MathlibExt.AlgebraicGeometry.SpaceFamilyCartesianCharts
import MathlibExt.AlgebraicGeometry.SpaceFamilyModuleStalks
import MathlibExt.AlgebraicGeometry.EtaleBaseChangeCoherence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Comparisons for derived inverse images of families
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AlgebraicSpaceComplexSourceSites ProperSpaceComplexFamilies
open ClassicalComplexesSourceModels SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources (RelativePerfectComplex)

noncomputable section
universe u
namespace MathlibExt.AlgebraicGeometry.SpaceFamily

attribute [local instance] HasDerivedCategory.standard
variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
  (P : PullbackSystem.{u}) (L : EtalePullbackSystem O) (R : ChartRestrictionSystem O)
  {D : ProperSpaceSituation.{u}} {T T' T'' : FamilyTest D}

private theorem good_model (T : FamilyTest D) (E : Derived (familySpace D T)) :
    ∃ K : CochainComplex (Modules (familySpace D T)) ℤ, (spaceTests R _).Good K ∧
      Nonempty (E ≅ DerivedCategory.Q.obj K) := by
  let X := DerivedCategory.Q.objPreimage E
  obtain ⟨F, ε, h⟩ := (spaceTests R (familySpace D T)).resolution
  have := (h X).1
  refine ⟨F.obj X, (h X).2, ⟨(DerivedCategory.Q.objObjPreimageIso E).symm ≪≫ ?_⟩⟩
  exact (asIso (DerivedCategory.Q.map (ε.app X))).symm

include L in
private theorem space_comparison (h : T ⟶ T') (K : CochainComplex (Modules (familySpace D T')) ℤ)
    (hK : (spaceTests R _).Good K) : IsIso ((pullCounit P (familyMap h)).app K) := by
  have := (P.derived (familyMap h)).hasLeftDerived
  have hi : (pull P (familyMap h)).IsLeftDerivedFunctor (pullCounit P (familyMap h))
      (HomologicalComplex.quasiIso (Modules (familySpace D T')) (.up ℤ)) := by
    unfold pull pullCounit derivedPullback derivedPullbackCounit
    infer_instance
  refine (spaceTests R (familySpace D T')).counit_iso
    ((P.module (familyMap h)).functor.mapHomologicalComplex (.up ℤ))
    (space_good P L R h).2 (pullCounit P (familyMap h)) (U := pull P (familyMap h)) K hK
    (inst := hi)

omit [SourceTheory.{u}] in
private theorem scheme_comparison {X Y : Scheme.{u}} (g : X ⟶ Y)
    (K : CochainComplex (EtaleModules O Y) ℤ) (hK : (schemeTests O Y).Good K) :
    IsIso ((etaleDerivedPullbackCounit (L.derived g)).app K) :=
  (schemeTests O Y).counit_iso ((etaleModulePullback (L.ringed g)).mapHomologicalComplex (.up ℤ))
    (scheme_good L g) (etaleDerivedPullbackCounit (L.derived g)) _ hK
    (inst := inferInstanceAs ((etaleDerivedPullback (L.derived g)).IsLeftDerivedFunctor
      (etaleDerivedPullbackCounit (L.derived g))
      (HomologicalComplex.quasiIso (EtaleModules O Y) (.up ℤ))))

include L R in
/-- Over a proper space situation, given the space and scheme pullback systems and normalized
chart restrictions, successive derived inverse images of any family complex are isomorphic
to its derived inverse image along the composite change of test. -/
public theorem derived_comp (g : T ⟶ T') (h : T' ⟶ T'') (E : Derived (familySpace D T'')) :
    Nonempty ((pull P (familyMap g)).obj ((pull P (familyMap h)).obj E) ≅
      (pull P (familyMap (g ≫ h))).obj E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := good_model R T'' E
  let M := ((P.module (familyMap h)).functor.mapHomologicalComplex (.up ℤ)).obj K
  have hM := (space_good P L R h).1 K hK
  have := space_comparison P L R h K hK
  have hg : IsIso ((pullCounit P (familyMap g)).app M) := space_comparison P L R g M hM
  have := space_comparison P L R (g ≫ h) K hK
  let eg := asIso ((pullCounit P (familyMap g)).app M)
  obtain ⟨c⟩ := rawComp P R g h
  exact ⟨(pull P (familyMap g)).mapIso ((pull P (familyMap h)).mapIso e ≪≫
      asIso ((pullCounit P (familyMap h)).app K)) ≪≫ eg ≪≫
    DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexCompIso c (.up ℤ)).app K) ≪≫
    (asIso ((pullCounit P (familyMap (g ≫ h))).app K)).symm ≪≫
    (pull P (familyMap (g ≫ h))).mapIso e.symm⟩

private theorem chart_comparison (h : T ⟶ T') (E : Derived (familySpace D T'))
    (a : PullbackChart (familyMap h)) :
    Nonempty ((chartDerivedRestriction (R.chart _ a.source)).obj ((pull P (familyMap h)).obj E) ≅
      (etaleDerivedPullback (L.derived a.schemeMap)).obj
        ((chartDerivedRestriction (R.chart _ a.target)).obj E)) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := good_model R T' E
  let U := chartModuleRestriction (R.chart _ a.source)
  let V := chartModuleRestriction (R.chart _ a.target)
  let M := ((P.module (familyMap h)).functor.mapHomologicalComplex (.up ℤ)).obj K
  let N := (V.mapHomologicalComplex (.up ℤ)).obj K
  have := space_comparison P L R h K hK
  have hN : IsIso ((etaleDerivedPullbackCounit (L.derived a.schemeMap)).app N) :=
    scheme_comparison L a.schemeMap _ (good_restrict R a.target K hK)
  let b := asIso ((etaleDerivedPullbackCounit (L.derived a.schemeMap)).app N)
  obtain ⟨c⟩ := rawChart P L R h a
  let d := DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex c (.up ℤ)).app K)
  exact ⟨U.mapDerivedCategory.mapIso ((pull P (familyMap h)).mapIso e ≪≫
      asIso ((pullCounit P (familyMap h)).app K)) ≪≫ U.mapDerivedCategoryFactors.app M ≪≫
    d ≪≫ b.symm ≪≫ (etaleDerivedPullback (L.derived a.schemeMap)).mapIso
      ((V.mapDerivedCategoryFactors.app K).symm ≪≫ V.mapDerivedCategory.mapIso e.symm)⟩

open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

set_option maxHeartbeats 700000 in
-- Identifying the two direct images unfolds the ring maps and the base-change functors.
omit [SourceTheory.{u}] in
private theorem identity_pull (X : Scheme.{u}) : Nonempty (etaleDerivedPullback (L.derived (𝟙 X)) ≅
    𝟭 (EtaleDerived O X)) := by
  have := (L.ringed (𝟙 X)).continuous
  let b : etaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale := EtaleBaseChangeCoherence.identity X
  have w : 𝟙 (etaleStructureRing O X) ≫
      (Functor.sheafPushforwardContinuousNatTrans b.hom _ _ _).app (etaleStructureRing O X) =
      (L.ringed (𝟙 X)).ringMap := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact ((L.ringed (𝟙 X)).ringMap_eq V.unop).symm
  let r : etaleModulePushforward (L.ringed (𝟙 X)) ≅ 𝟭 (EtaleModules O X) :=
    (SheafOfModules.pushforwardCongr₂.{u} (G := 𝟭 X.Etale) (S := etaleStructureRing O X)
      (ψ := (L.ringed (𝟙 X)).ringMap) (𝟙 (etaleStructureRing O X)) b w).symm
  let l := (etalePullPushAdjunction (L.ringed (𝟙 X))).leftAdjointIdIso r
  let a := NatIso.mapHomologicalComplex l (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ (.up ℤ)
  let j : DerivedCategory.Q ⋙ 𝟭 (EtaleDerived O X) ≅
      etalePullbackBeforeDeriving (L.ringed (𝟙 X)) :=
    Functor.rightUnitor DerivedCategory.Q ≪≫ (Functor.leftUnitor DerivedCategory.Q).symm ≪≫
      Functor.isoWhiskerRight a.symm DerivedCategory.Q
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (EtaleModules O X) (.up ℤ)) (𝟭 (EtaleDerived O X)) j
  exact ⟨Functor.leftDerivedUnique (𝟭 (EtaleDerived O X)) (etaleDerivedPullback (L.derived (𝟙 X)))
    (etaleDerivedPullbackCounit (L.derived (𝟙 X))) j.hom
      (HomologicalComplex.quasiIso (EtaleModules O X) (.up ℤ))⟩

omit [SourceTheory.{u}] in
private theorem transport_chart {X Y X' Y' : Scheme.{u}} (a : X = X') (b : Y = Y')
    (f : X' ⟶ Y') (K : EtaleDerived O X) (M : EtaleDerived O Y)
    (w : Nonempty (K ≅ (etaleDerivedPullback (L.derived (eqToHom a ≫ f ≫ eqToHom b.symm))).obj M)) :
    Nonempty ((etaleDerivedPullback (L.derived (eqToHom a.symm))).obj K ≅
      (etaleDerivedPullback (L.derived f)).obj
        ((etaleDerivedPullback (L.derived (eqToHom b.symm))).obj M)) := by
  subst X' Y'
  simp only [eqToHom_refl] at w ⊢
  obtain ⟨e⟩ := w
  obtain ⟨i⟩ := identity_pull L X
  obtain ⟨j⟩ := identity_pull L Y
  exact ⟨i.app K ≪≫ e ≪≫ (etaleDerivedPullback (L.derived f)).mapIso (j.app M).symm⟩

/-- Given the pullback systems and chart restrictions, a ring map inducing a commutative
square of relative affine charts over a change of test identifies the two derived inverse
images of any family complex, one via each chart, up to isomorphism. -/
public theorem derived_chart (h : T ⟶ T') (E : Derived (familySpace D T'))
    (U : RelativeAffineChart T) (V : RelativeAffineChart T') (f : V.B ⟶ U.B)
    (hf : U.chart.map ≫ sheafMap (familyMap h) =
      EtaleSpacePresentations.represented.map
        (eqToHom U.scheme_eq ≫ Spec.map f ≫ eqToHom V.scheme_eq.symm) ≫ V.chart.map) :
    Nonempty ((affineRestriction L R U).obj ((pull P (familyMap h)).obj E) ≅
      (etaleDerivedPullback (L.derived (Spec.map f))).obj ((affineRestriction L R V).obj E)) := by
  exact transport_chart L U.scheme_eq V.scheme_eq (Spec.map f)
    ((chartDerivedRestriction (R.chart _ U.chart)).obj ((pull P (familyMap h)).obj E))
    ((chartDerivedRestriction (R.chart _ V.chart)).obj E)
    (chart_comparison P L R h E ⟨U.chart, V.chart, _, hf⟩)

omit [SourceTheory.{u}] in
/-- Given the affine module and étale pullback systems, the derived inverse image of the
object associated to a relative perfect presentation over a flat chart is again isomorphic
to such an object after base change followed by flat refinement. -/
public theorem derived_affine (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    {A A' B C : CommRingCat.{u}} {α : A ⟶ B} {β : A' ⟶ C} {f : B ⟶ C}
    (hα : RingHom.Flat α.hom) (hf : FlatRefinement α β f) (K : RelativePerfectComplex α) :
    ∃ K' : RelativePerfectComplex β,
      Nonempty ((etaleDerivedPullback (L.derived (Spec.map f))).obj
        (associatedEtaleDerived (J B) K.complex) ≅ associatedEtaleDerived (J C) K'.complex) := by
  obtain ⟨K', e⟩ := perfect_extension hα hf K
  obtain ⟨F, p, hb, hp, hq, hq'⟩ := resolved_extension hα hf K
  obtain ⟨a⟩ := raw_affine L (J B) (J C) f
  have := scheme_comparison L (Spec.map f) _ (Affine.affine_good (J B) F hb hp)
  let t := asIso ((etaleDerivedPullbackCounit (L.derived (Spec.map f))).app
    (associatedEtaleComplex (J B) F))
  let u := asIso (DerivedCategory.Q.map (((J B).functor.mapHomologicalComplex (.up ℤ)).map p))
  let v := asIso (DerivedCategory.Q.map (((J C).functor.mapHomologicalComplex (.up ℤ)).map
    (((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).map p)))
  let b := DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex a (.up ℤ)).app F)
  refine ⟨K', ⟨?_⟩⟩
  rw [e]
  exact (etaleDerivedPullback (L.derived (Spec.map f))).mapIso u.symm ≪≫ t ≪≫ b ≪≫ v

end MathlibExt.AlgebraicGeometry.SpaceFamily
