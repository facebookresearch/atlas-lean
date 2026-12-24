/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Open base change for continuous coefficient modules

For a refinement `r` from `d` to `c`, the specified exchange map from derived extension by
zero along `d.openMap` to derived extension by zero along `c.openMap` followed by derived
pullback along `r.map` is invertible under the hypotheses of `RefinementExchange`.

The site constructions adapt `ProEtaleCohomologyFunctoriality.baseChange` and
`ProEtaleCohomologyFunctoriality.baseChangeContinuous`. The comparison on complexes uses the
same construction as `AdicDerivedCompactSupports.refinementCochainPasting`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry
open ContinuousAdicRingModules AdicRingedSiteOperations AdicDerivedCompactSupports
open ProEtaleCohomologyFunctoriality (baseChange)

attribute [local instance] HasDerivedCategory.standard

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {X Y Z : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]

-- Postcomposition with the open immersion does not change the underlying scheme of an object.
-- Pullbacks and covers can therefore be checked after forgetting the structure map.
private def openSite : X.ProEt ⥤ Y.ProEt :=
  MorphismProperty.Over.map (P := @WeaklyEtale) (f := j) ⊤ inferInstance

local instance openSiteContinuous :
    (openSite j).IsContinuous (ProEt.topology X) (ProEt.topology Y) := by
  have : PreservesLimitsOfShape WalkingCospan
      (openSite j ⋙ (ProEt.forget Y ⋙ Over.forget Y)) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (ProEt.forget X ⋙ Over.forget X))
  have : PreservesLimitsOfShape WalkingCospan (openSite j) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (ProEt.forget Y ⋙ Over.forget Y)
  suffices (openSite j).PreservesOneHypercovers.{1} (ProEt.topology X) (ProEt.topology Y) from
    Functor.isContinuous_of_preservesOneHypercovers.{1} _ _ _
  apply Functor.PreservesOneHypercovers.of_coverPreserving
  have h : CoverPreserving (ProEt.topology X) (proetaleTopology.over Y)
      (openSite j ⋙ ProEt.forget Y) := by
    change CoverPreserving _ _ (ProEt.forget X ⋙ Over.map j)
    exact .comp _ _ (.of_isContinuous _ _ (proetaleTopology.over X))
      (proetaleTopology.over_map_coverPreserving j)
  refine ⟨fun {U S} hS ↦ ?_⟩
  have ht : ProEt.topology Y = (ProEt.forget Y).restrictedTopology (proetaleTopology.over Y) :=
    MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology
      proetalePrecoverage proetalePrecoverage_le_precoverage_weaklyEtale
  rw [ht, Functor.mem_restrictedTopology_iff, ← Sieve.functorPushforward_comp]
  exact h.cover_preserve hS

private def siteAdjunction : openSite j ⊣ baseChange j := by
  let : MorphismProperty.HasPullbacksAlong (@WeaklyEtale : MorphismProperty Scheme) j :=
    ⟨fun _ _ ↦ inferInstance⟩
  let : MorphismProperty.IsStableUnderBaseChangeAlong
      (@WeaklyEtale : MorphismProperty Scheme) j :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  exact MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j inferInstance trivial

private def restrictionMap : coefficientRing E X ⟶
    ((openSite j).sheafPushforwardContinuous RingCat.{1} (ProEt.topology X)
      (ProEt.topology Y)).obj (coefficientRing E Y) :=
  𝟙 _

private def restriction : ModuleSheaf E Y ⥤ ModuleSheaf E X :=
  SheafOfModules.pushforward (restrictionMap E j)

private def restrictionAdjunction : restriction E j ⊣ pushforward E j := by
  refine SheafOfModules.pushforwardPushforwardAdj (siteAdjunction j) (restrictionMap E j)
    (coefficientPushforward E j) ?_ ?_
  · ext U a
    rfl
  · ext U a
    let a' : C(U.unop.left, ULift.{1} E) := a
    apply ContinuousMap.ext
    intro x
    change a' ((((siteAdjunction j).unit.app U.unop).left ≫
      pullback.fst (U.unop.hom ≫ j) j).base.hom x) = a' x
    have eq : ((siteAdjunction j).unit.app U.unop).left ≫
        pullback.fst (U.unop.hom ≫ j) j = 𝟙 _ := pullback.lift_fst _ _ _
    rw [eq]
    rfl

variable (k : X ⟶ Z) [IsOpenImmersion k] (p : Z ⟶ Y)

-- Over the common open, the projection from the base change of U is an isomorphism.
private def siteComparison (h : IsPullback k (𝟙 X) p j) :
    openSite k ≅ openSite j ⋙ baseChange p := by
  let pb (U : X.ProEt) : IsPullback (𝟙 U.left) (U.hom ≫ k) (U.hom ≫ j) p :=
    ((IsPullback.id_vert U.hom).paste_horiz h).flip
  refine NatIso.ofComponents (fun U ↦ MorphismProperty.Over.isoMk (pb U).isoPullback
    (pb U).isoPullback_hom_snd) ?_
  intro U V f
  apply (ProEt.forget Z).map_injective
  apply Over.OverMorphism.ext
  change f.left ≫ (pb V).isoPullback.hom =
    (pb U).isoPullback.hom ≫ ((baseChange p).map ((openSite j).map f)).left
  have fst : (pb V).isoPullback.inv = pullback.fst (V.hom ≫ j) p :=
    by rw [← cancel_epi (pb V).isoPullback.hom, Iso.hom_inv_id, IsPullback.isoPullback_hom_fst]
  apply (cancel_mono (pb V).isoPullback.inv).mp
  have hf : ((baseChange p).map ((openSite j).map f)).left ≫ pullback.fst (V.hom ≫ j) p =
      pullback.fst (U.hom ≫ j) p ≫ f.left := pullback.lift_fst _ _ _
  erw [fst, Category.assoc, Category.assoc, hf, IsPullback.isoPullback_hom_fst,
    IsPullback.isoPullback_hom_fst_assoc, Category.id_comp, Category.comp_id]

private def restrictionComparison (h : IsPullback k (𝟙 X) p j) :
    pushforward E p ⋙ restriction E j ≅ restriction E k := by
  letI := Functor.isContinuous_comp (openSite j) (baseChange p)
    (ProEt.topology X) (ProEt.topology Y) (ProEt.topology Z)
  refine SheafOfModules.pushforwardComp (restrictionMap E j) (coefficientPushforward E p) ≪≫
    SheafOfModules.pushforwardCongr₂ _ (siteComparison j k p h) ?_
  apply ObjectProperty.hom_ext
  ext U a
  let a' : C(U.unop.left, ULift.{1} E) := a
  apply ContinuousMap.ext
  intro x
  change a' ((((siteComparison j k p h).hom.app U.unop).left ≫
    pullback.fst (U.unop.hom ≫ j) p).base.hom x) = a' x
  have e : ((siteComparison j k p h).hom.app U.unop).left ≫
      pullback.fst (U.unop.hom ≫ j) p = 𝟙 _ :=
    ((IsPullback.id_vert U.unop.hom).paste_horiz h).flip.isoPullback_hom_fst
  rw [e]
  rfl

private def restrictionId (X : Scheme.{0}) : restriction E (𝟙 X) ≅ 𝟭 (ModuleSheaf E X) := by
  let i : 𝟭 X.ProEt ≅ openSite (𝟙 X) :=
    (MorphismProperty.Over.mapId (P := @WeaklyEtale) ⊤ X).symm
  refine SheafOfModules.pushforwardCongr₂ (F := 𝟭 X.ProEt) (restrictionMap E (𝟙 X))
    (ψ := 𝟙 (coefficientRing E X)) i ?_ ≪≫ SheafOfModules.pushforwardId _
  apply ObjectProperty.hom_ext
  ext U a
  rfl

variable [(pushforward E j).IsRightAdjoint] [(pullback E j).IsRightAdjoint]

private def pullbackRestriction : pullback E j ≅ restriction E j :=
  (pullbackPushforwardAdjunction E j).leftAdjointUniq (restrictionAdjunction E j)

-- Apply the comparison to the self-intersection of the open immersion. The adjoint triple
-- transfers full faithfulness from direct image to extension by zero.
private theorem extensionUnitIso : IsIso (extensionAdjunction E j).unit := by
  let t : Adjunction.Triple (extensionByZero E j) (pullback E j) (pushforward E j) :=
    ⟨extensionAdjunction E j, pullbackPushforwardAdjunction E j⟩
  apply t.isIso_unit_iff_isIso_counit.mpr
  exact t.adj₂.isIso_counit_of_iso (Functor.isoWhiskerLeft _ (pullbackRestriction E j) ≪≫
    restrictionComparison E j (𝟙 X) j (IsPullback.of_horiz_isIso_mono ⟨rfl⟩) ≪≫ restrictionId E X)

private def extensionComparison [(pushforward E k).IsRightAdjoint]
    [(pullback E k).IsRightAdjoint] [(pushforward E p).IsRightAdjoint]
    (h : IsPullback k (𝟙 X) p j) : extensionByZero E j ⋙ pullback E p ≅ extensionByZero E k :=
  (((extensionAdjunction E j).comp (pullbackPushforwardAdjunction E p)).ofNatIsoRight
    (Functor.isoWhiskerLeft _ (pullbackRestriction E j) ≪≫ restrictionComparison E j k p h ≪≫
      (pullbackRestriction E k).symm)).leftAdjointUniq (extensionAdjunction E k)

variable [ModuleInjectives E] [PreservesFiniteLimits (pullback E j)]
  [PreservesFiniteLimits (extensionByZero E j)] [OpenDerivedAdjunction E j]

private theorem derivedUnitIso :
    IsIso (OpenDerivedAdjunction.adjunction (E := E) (j := j)).unit := by
  have := Localization.essSurj DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (ModuleSheaf E X))
  suffices ∀ K, IsIso ((OpenDerivedAdjunction.adjunction (E := E) (j := j)).unit.app K) from
    NatIso.isIso_of_isIso_app _
  intro K
  rw [← NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Plus.Q.objObjPreimageIso K),
    OpenDerivedAdjunction.unit_normalization]
  have := extensionUnitIso E j
  have e (L : Cochains E X) : IsIso ((extensionCochainUnit E j).app L) := by
    have := (CochainComplex.Plus.fullyFaithfulι (ModuleSheaf E X)).reflectsIsomorphisms
    have : IsIso ((CochainComplex.Plus.ι (ModuleSheaf E X)).map
        ((extensionCochainUnit E j).app L)) :=
      inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex (asIso (extensionAdjunction E j).unit)
        (.up ℤ)).hom.app L.obj))
    exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι (ModuleSheaf E X))
  let L := DerivedCategory.Plus.Q.objPreimage K
  let M := (extensionByZero E j).mapCochainComplexPlus.obj L
  have := (extensionNormalization E j).unitIsIso L
  have := (pullbackNormalization E j).unitIsIso M
  let i := DerivedCategory.Plus.Q.mapIso (asIso ((extensionCochainUnit E j).app L)) ≪≫
    asIso ((pullback E j).rightDerivedFunctorPlusUnit.app M) ≪≫
    (derivedPullback E j).mapIso (asIso ((extensionByZero E j).rightDerivedFunctorPlusUnit.app L))
  exact (inferInstance : IsIso i.hom)

-- An objectwise comparison suffices: it places the target of the specified exchange map
-- in the essential image of extension by zero, where the derived counit is invertible.
private def derivedExtensionComparison [(pushforward E k).IsRightAdjoint]
    [(pullback E k).IsRightAdjoint] [(pushforward E p).IsRightAdjoint]
    [PreservesFiniteLimits (extensionByZero E k)] [PreservesFiniteLimits (pullback E p)]
    (h : IsPullback k (𝟙 X) p j) (K : Derived E X) :
    (derivedPullback E p).obj ((derivedExtensionByZero E j).obj K) ≅
      (derivedExtensionByZero E k).obj K := by
  have := Localization.essSurj DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (ModuleSheaf E X))
  let L := DerivedCategory.Plus.Q.objPreimage K
  let e : DerivedCategory.Plus.Q.obj L ≅ K := DerivedCategory.Plus.Q.objObjPreimageIso K
  let M := (extensionByZero E j).mapCochainComplexPlus.obj L
  let i : (pullback E p).mapCochainComplexPlus.obj M ≅
      (extensionByZero E k).mapCochainComplexPlus.obj L :=
    (CochainComplex.Plus.fullyFaithfulι (ModuleSheaf E Z)).preimageIso
      ((Functor.mapHomologicalComplexCompIso (extensionComparison E j k p h) (.up ℤ)).app L.obj)
  have := (extensionNormalization E j).unitIsIso L
  have := (extensionNormalization E k).unitIsIso L
  have := (pullbackNormalization E p).unitIsIso M
  exact (derivedPullback E p).mapIso ((derivedExtensionByZero E j).mapIso e.symm ≪≫
      (asIso ((extensionByZero E j).rightDerivedFunctorPlusUnit.app L)).symm) ≪≫
    (asIso ((pullback E p).rightDerivedFunctorPlusUnit.app M)).symm ≪≫
    DerivedCategory.Plus.Q.mapIso i ≪≫
    asIso ((extensionByZero E k).rightDerivedFunctorPlusUnit.app L) ≪≫
    (derivedExtensionByZero E k).mapIso e

/-- Open base change along a refinement of compactifications. -/
public theorem refinementExchange (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X S : Scheme} {f : X ⟶ S} {c d : Compactification f}
    (r : Refinement c d) [(pushforward E c.openMap).IsRightAdjoint]
    [(pushforward E d.openMap).IsRightAdjoint] [(pushforward E r.map).IsRightAdjoint]
    [RingedRefinementPasting E r] [ModuleInjectives E]
    [PreservesFiniteLimits (pullback E c.openMap)] [PreservesFiniteLimits (pullback E d.openMap)]
    [PreservesFiniteLimits (pullback E r.map)] [(pullback E c.openMap).IsRightAdjoint]
    [(pullback E d.openMap).IsRightAdjoint] [PreservesFiniteLimits (extensionByZero E c.openMap)]
    [PreservesFiniteLimits (extensionByZero E d.openMap)] [OpenDerivedAdjunction E c.openMap]
    [OpenDerivedAdjunction E d.openMap] : RefinementExchange E r where
  mapIsIso K := by
    have := derivedUnitIso E c.openMap
    have := derivedUnitIso E d.openMap
    let adj := OpenDerivedAdjunction.adjunction (E := E) (j := d.openMap)
    let ff := adj.fullyFaithfulLOfIsIsoUnit
    have := ff.faithful
    have := ff.full
    have := adj.isIso_counit_app_of_iso
      (derivedExtensionComparison E c.openMap d.openMap r.map r.cartesian K)
    rw [extensionRefinementMap, Adjunction.homEquiv_counit]
    infer_instance

end WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted
