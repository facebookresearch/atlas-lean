/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EnhancedIndQuotientModels
public import MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedCohomologySource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedLocalizationSource
public import MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
public import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedTensorSource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualOrdinaryIndSource

import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageSource
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Bounded direct image along the closed boundary

`actual_closed_boundary_bounded` follows from exactness on compact sheaves,
passage to filtered presentations and comparison with termwise direct image.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open MathlibExt.AlgebraicGeometry.BorderedRealSpaceModels
open MathlibExt.AlgebraicGeometry.BorderedIndDerivedModels

attribute [local instance] sourceAbelianPreadditive

attribute [local instance] HasDerivedCategory.standard

section Helpers

open CategoryTheory.Limits TopologicalSpace
open MathlibExt.AlgebraicGeometry.IndSheafKanExtensions

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable (k : Type) [Field k] {X Y : TopCat.{0}}

-- A local lift on the closed subspace extends to a neighbourhood by removing
-- the image of the complement. Off the image the empty open suffices.
private theorem push_epi (f : X ⟶ Y) (hc : IsClosedMap f) (hi : Function.Injective f)
    {A G : OrdinarySheaf k X} (p : A ⟶ G) [Epi p] :
    Epi ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).map p) := by
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi, TopCat.Presheaf.isLocallySurjective_iff]
  intro U t y hy
  let U' := (Opens.map f).obj U
  change G.presheaf.obj (.op U') at t
  obtain ⟨V, hV, s, hs, hyv⟩ : ∃ (V : Opens X) (hV : V ≤ U')
      (s : A.presheaf.obj (.op V)), p.hom.app (.op V) s =
        G.presheaf.map (homOfLE hV).op t ∧ ∀ x, f x = y → x ∈ V := by
    by_cases h : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨V, hV, ⟨s, hs⟩, hx⟩ := (TopCat.Presheaf.isLocallySurjective_iff p.hom).mp
        ((TopCat.Sheaf.isLocallySurjective_iff_epi p).mpr inferInstance) U' t x hy
      exact ⟨V, hV, s, hs, fun z hz => hi hz ▸ hx⟩
    · refine ⟨⊥, bot_le, 0, ?_, fun x hx => (h ⟨x, hx⟩).elim⟩
      exact TopCat.Presheaf.section_ext G ⊥ _ _ fun x hx => (show False from hx).elim
  let W : Opens Y := U ⊓ ⟨_, (hc _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have hW : (Opens.map f).obj W ≤ V := by
    intro x hx
    by_contra hn
    exact hx.2 ⟨x, hn, rfl⟩
  refine ⟨W, inf_le_left, ⟨A.presheaf.map (homOfLE hW).op s, ?_⟩,
    hy, fun ⟨x, hx, e⟩ => hx (hyv x e)⟩
  change p.hom.app _ (A.presheaf.map (homOfLE hW).op s) =
    G.presheaf.map (homOfLE (hW.trans hV)).op t
  rw [← ConcreteCategory.comp_apply, p.hom.naturality, ConcreteCategory.comp_apply, hs,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem compact_exact [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (P : CompactPushforwardSource k f) (hc : IsClosedMap f)
    (hi : Function.Injective f) :
    PreservesFiniteLimits (compactPushforward k f P) ∧
      PreservesFiniteColimits (compactPushforward k f P) := by
  let L := IsCompactSupported k X
  have sub : L.IsClosedUnderSubobjects := by
    constructor
    intro A G p _ hG
    apply IsCompact.of_isClosed_subset (show IsCompact (ordinarySupport k X G) from hG)
      isClosed_closure
    apply (ordinarySupport_subset_iff k X A isClosed_closure).2
    intro x hx
    let S := TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ TopCat.Presheaf.stalkFunctor _ x
    exact IsZero.of_mono (S.map p)
      ((ordinarySupport_subset_iff k X G isClosed_closure).1 Set.Subset.rfl x hx)
  have quo : L.IsClosedUnderQuotients := by
    constructor
    intro A G p _ hA
    apply IsCompact.of_isClosed_subset (show IsCompact (ordinarySupport k X A) from hA)
      isClosed_closure
    apply (ordinarySupport_subset_iff k X G isClosed_closure).2
    intro x hx
    let S := TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ TopCat.Presheaf.stalkFunctor _ x
    exact IsZero.of_epi (S.map p)
      ((ordinarySupport_subset_iff k X A isClosed_closure).1 Set.Subset.rfl x hx)
  have hker := L.preservesKernels_ι
  have hL : PreservesFiniteLimits L.ι := Functor.preservesFiniteLimits_of_preservesKernels _
  let R := (IsCompactSupported k Y).ι
  let T := compactPushforward k f P
  have hTR : PreservesFiniteLimits (T ⋙ R) :=
    inferInstanceAs (PreservesFiniteLimits (L.ι ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} k) f))
  have hT : PreservesFiniteLimits T := preservesFiniteLimits_of_reflects_of_preserves T R
  have : T.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ hT
  refine ⟨hT, (T.preservesFiniteColimits_iff_forall_exact_map_and_epi).2 fun S hS =>
    ⟨((T.preservesFiniteLimits_iff_forall_exact_map_and_mono).1 hT S hS).1, ?_⟩⟩
  have := hS.epi_g
  have := L.preservesCokernels_ι
  have := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels L.ι
  have : Epi (R.map (T.map S.g)) := push_epi k f hc hi (L.ι.map S.g)
  exact R.epi_of_epi_map this

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
  {I : Type} [SmallCategory I] [IsFiltered I]

private theorem final_stage (A : I ⥤ C) :
    ((colimit.cocone (A ⋙ Ind.yoneda)).toCostructuredArrow ⋙
      CostructuredArrow.pre A Ind.yoneda _).Final := by
  let c := colimit.cocone (A ⋙ Ind.yoneda)
  let J := Ind.inclusion C
  let e := Functor.isoWhiskerLeft A (Ind.yonedaCompInclusion (C := C))
  have h := (IsColimit.precomposeInvEquiv e (J.mapCocone c)).symm
    (isColimitOfPreserves J (colimit.isColimit _))
  refine @Functor.final_of_comp_full_faithful _ _ _ _ _ _ _
    (CostructuredArrow.post Ind.yoneda J c.pt) _ _ ?_
  refine @Functor.final_of_comp_full_faithful _ _ _ _ _ _ _
    (CostructuredArrow.mapNatIso (Ind.yonedaCompInclusion (C := C))).functor _ _ ?_
  exact Presheaf.final_toCostructuredArrow_comp_pre A h

-- Evaluate the pointwise extension on a filtered diagram of generators.
private def stageIso (G : C ⥤ E) (T : Ind C ⥤ Ind E)
    (u : G ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T) [T.IsLeftKanExtension u]
    (I : Type) [SmallCategory I] [IsFiltered I] :
    (Functor.whiskeringRight I C E).obj G ⋙ Ind.lim I ≅ Ind.lim I ⋙ T := by
  have := hasPointwiseLeftKanExtension_ind_yoneda (G ⋙ Ind.yoneda)
  let c (A : I ⥤ C) : Cocone ((A ⋙ G) ⋙ Ind.yoneda) :=
    ((Functor.LeftExtension.mk T u).coconeAt (colimit (A ⋙ Ind.yoneda))).whisker
      ((colimit.cocone (A ⋙ Ind.yoneda)).toCostructuredArrow ⋙
        CostructuredArrow.pre A Ind.yoneda _)
  let hc (A : I ⥤ C) : IsColimit (c A) := by
    have := final_stage A
    exact (Functor.Final.isColimitWhiskerEquiv _ _).symm
      (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension T u _)
  refine NatIso.ofComponents (fun A =>
    (colimit.isColimit _).coconePointUniqueUpToIso (hc A)) ?_
  intro A B p
  apply colimit.hom_ext
  intro i
  change colimit.ι _ i ≫ colimMap (Functor.whiskerRight (Functor.whiskerRight p G)
    Ind.yoneda) ≫ colimit.desc _ (c B) = colimit.ι _ i ≫ colimit.desc _ (c A) ≫
      T.map (colimMap (Functor.whiskerRight p Ind.yoneda))
  rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
  change (G ⋙ Ind.yoneda).map (p.app i) ≫ u.app _ ≫ T.map (colimit.ι (B ⋙ Ind.yoneda) i) =
    (u.app _ ≫ T.map (colimit.ι (A ⋙ Ind.yoneda) i)) ≫ T.map _
  rw [u.naturality_assoc, Functor.comp_map, Category.assoc, ← T.map_comp, ← T.map_comp,
    ι_colimMap]
  rfl

private theorem ind_exact [Abelian C] [Abelian E] [Abelian (Ind C)] [Abelian (Ind E)]
    (G : C ⥤ E) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (T : Ind C ⥤ Ind E) [T.Additive]
    (u : G ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T) [T.IsLeftKanExtension u] :
    T.PreservesHomology := by
  have both (A B : Ind C) (f g : A ⟶ B) :
      PreservesLimit (parallelPair f g) T ∧ PreservesColimit (parallelPair f g) T := by
    obtain ⟨P⟩ := nonempty_indParallelPairPresentation A.2 B.2
      ((Ind.inclusion _).map f) ((Ind.inclusion _).map g)
    let e := P.parallelPairIsoParallelPairCompIndYoneda (f := f) (g := g)
    let K := parallelPair P.φ P.ψ
    have hl : PreservesLimit K (Ind.lim P.I ⋙ T) :=
      preservesLimit_of_natIso K (stageIso G T u P.I)
    have hc : PreservesColimit K (Ind.lim P.I ⋙ T) :=
      preservesColimit_of_natIso K (stageIso G T u P.I)
    rw [preservesLimit_iff_of_iso_diagram T e, preservesColimit_iff_of_iso_diagram T e]
    exact ⟨preservesLimit_of_preserves_limit_cone
      (isLimitOfPreserves (Ind.lim P.I) (limit.isLimit K))
      (isLimitOfPreserves (Ind.lim P.I ⋙ T) (limit.isLimit K)),
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves (Ind.lim P.I) (colimit.isColimit K))
        (isColimitOfPreserves (Ind.lim P.I ⋙ T) (colimit.isColimit K))⟩
  have : ∀ {A B : Ind C} (f : A ⟶ B), PreservesLimit (parallelPair f 0) T :=
    fun f => (both _ _ f 0).1
  have : ∀ {A B : Ind C} (f : A ⟶ B), PreservesColimit (parallelPair f 0) T :=
    fun f => (both _ _ f 0).2
  have := T.preservesFiniteLimits_of_preservesKernels
  have := T.preservesFiniteColimits_of_preservesCokernels
  infer_instance

private theorem derived_zero [Abelian C] [Abelian E] (T : C ⥤ E) [T.Additive]
    [T.PreservesHomology] [(beforeRightDerivation T).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso C (.up ℤ))]
    (F : DerivedCategory C) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor C n).obj F)) :
    IsZero ((DerivedCategory.homologyFunctor E n).obj
      (((beforeRightDerivation T).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso C (.up ℤ))).obj F)) := by
  let W := HomologicalComplex.quasiIso C (.up ℤ)
  let R := (beforeRightDerivation T).totalRightDerived DerivedCategory.Q W
  let α := (beforeRightDerivation T).totalRightDerivedUnit DerivedCategory.Q W
  have hinv : W.IsInvertedBy (beforeRightDerivation T) := by
    intro K L p (hp : QuasiIso p)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso E
      ((T.mapHomologicalComplex (.up ℤ)).map p)).2 inferInstance
  have : IsIso α := Functor.isIso_of_isRightDerivedFunctor_of_inverts R α hinv
  let K := DerivedCategory.Q.objPreimage F
  let e := DerivedCategory.Q.objObjPreimageIso F
  have hK := h.of_iso (((DerivedCategory.homologyFunctor C n).mapIso e).symm ≪≫
    (DerivedCategory.homologyFunctorFactors C n).app K).symm
  apply (T.map_isZero hK).of_iso
  exact (DerivedCategory.homologyFunctor E n).mapIso
    (R.mapIso e.symm ≪≫ (asIso (α.app K)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors E n).app _ ≪≫ (K.sc n).mapHomologyIso T

end Helpers

/-- A genuine closed-boundary direct image preserves boundedness in the source quotient. -/
public theorem actual_closed_boundary_bounded (k : Type) [Field k] (B : BorderedSpace)
    [B.HasLocallyCompactAmbient]
    [CompactSheafSource k (boundarySpace B)] [CompactSheafSource k B.ambient]
    (P : CompactPushforwardSource k (boundaryInclusion B))
    (D : IndPushforwardSource k (boundaryInclusion B) P)
    [(indProperImage k (boundaryInclusion B) P D).Additive]
    (H : DerivedIndPushforwardSource k (boundaryInclusion B) P D)
    (F : BoundedIndDerived k (boundarySpace B)) :
    IsBounded k B.ambient ((derivedIndProperImage k (boundaryInclusion B) P D H).obj F.obj)
    := by
  obtain ⟨a, b, h⟩ := F.property
  obtain ⟨hl, hc⟩ := compact_exact k (boundaryInclusion B) P
    (boundaryInclusion_proper B).isClosedMap Subtype.val_injective
  have := D.hasKan
  have : (indProperImage k (boundaryInclusion B) P D).IsLeftKanExtension
      (compactPushforwardUnit k (boundaryInclusion B) P D) := by
    unfold indProperImage compactPushforwardUnit
    infer_instance
  have := ind_exact (compactPushforward k (boundaryInclusion B) P)
    (indProperImage k (boundaryInclusion B) P D)
    (compactPushforwardUnit k (boundaryInclusion B) P D)
  have : (beforeRightDerivation (indProperImage k (boundaryInclusion B) P D)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (IndSheaf k (boundarySpace B)) (.up ℤ)) := H.hasDerived
  exact ⟨a, b, fun n hn => derived_zero (indProperImage k (boundaryInclusion B) P D)
    F.obj n (h n hn)⟩

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
