/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKernelReconstructionModels
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualClosedBoundaryBounded
import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageSource
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Descent of the coefficient functor for enhanced modules

Forgetting the module structure and passing to the enhanced quotient inverts the weak
morphisms defining the enhanced module category.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.NativeKernelHomECompatibilityWanted

open MathlibExt.AlgebraicGeometry NativeKernelReconstructionModels
open _root_.CategoryTheory _root_.CategoryTheory.Limits TopologicalSpace
open CompactSupportIndSheaves NativeIndDifferentialContexts NativeIndModuleInverseModels
open NativeEnhancedModuleGeometry NativeEnhancedKernelFunctorModels NativeRingedIndImageModels
open ProjectiveExponentialSectionModels ProductDifferentialOperatorModels
open BorderedIndDerivedModels EnhancedIndQuotientModels EnhancedConvolutionModels
open BoundedIndOperationSources IndSheafInverseImageModels IndSheafPushforwardModels
open MathlibExt.CategoryTheory.NativeBoundedBimoduleModels
open MathlibExt.CategoryTheory.NativeEnhancedBimoduleQuotients

attribute [local instance] HasDerivedCategory.standard reconstructionIndPreadditive
  reconstructionModulePreadditive

section BimoduleLimits

open CategoryTheory.MonoidalCategory MonObj

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [Abelian C]
  {R S : Mon C} {M N : Bimod R S} (f g : M ⟶ N)

private theorem forgetEqualizer :
    PreservesLimit (parallelPair f g) (Bimod.forget (B := S) R) := by
  let i := equalizer.ι f.hom g.hom
  have hi : i ≫ f.hom = i ≫ g.hom := equalizer.condition _ _
  obtain ⟨l, hl⟩ := Fork.IsLimit.lift' (equalizerIsEqualizer f.hom g.hom)
    (R.X ◁ i ≫ M.actLeft) (by rw [Category.assoc, Category.assoc, f.left_act_hom,
      g.left_act_hom, ← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, hi, whiskerLeft_comp])
  obtain ⟨r, hr⟩ := Fork.IsLimit.lift' (equalizerIsEqualizer f.hom g.hom)
    (i ▷ S.X ≫ M.actRight) (by rw [Category.assoc, Category.assoc, f.right_act_hom,
      g.right_act_hom, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, hi,
      comp_whiskerRight])
  change l ≫ i = _ at hl
  change r ≫ i = _ at hr
  let K : Bimod R S := {
    X := equalizer f.hom g.hom
    actLeft := l
    actRight := r
    one_actLeft := by
      rw [← cancel_mono i, Category.assoc, hl, ← whisker_exchange_assoc, M.one_actLeft,
        leftUnitor_naturality]
    actRight_one := by
      rw [← cancel_mono i, Category.assoc, hr, whisker_exchange_assoc, M.actRight_one,
        rightUnitor_naturality]
    left_assoc := by
      rw [← cancel_mono i, Category.assoc, hl, ← whisker_exchange_assoc, M.left_assoc,
        associator_naturality_right_assoc, Category.assoc, Category.assoc, hl,
        ← Category.assoc (R.X ◁ l), ← whiskerLeft_comp, hl, whiskerLeft_comp, Category.assoc]
    right_assoc := by
      rw [← cancel_mono i, Category.assoc, hr, whisker_exchange_assoc, M.right_assoc,
        associator_inv_naturality_left_assoc, Category.assoc, Category.assoc, hr,
        ← Category.assoc (r ▷ S.X), ← comp_whiskerRight, hr, comp_whiskerRight, Category.assoc]
    middle_assoc := by
      rw [← cancel_mono i, Category.assoc, hr, ← Category.assoc, ← comp_whiskerRight, hl,
        comp_whiskerRight, Category.assoc, M.middle_assoc, associator_naturality_middle_assoc,
        Category.assoc, Category.assoc, hl, ← Category.assoc (R.X ◁ r), ← whiskerLeft_comp,
        hr, whiskerLeft_comp, Category.assoc] }
  let j : K ⟶ M := ⟨i, hl, hr⟩
  have hj : j ≫ f = j ≫ g := Bimod.hom_ext _ _ hi
  refine preservesLimit_of_preserves_limit_cone (t := Fork.ofι j hj) ?_
    ((isLimitMapConeForkEquiv _ hj).symm (equalizerIsEqualizer f.hom g.hom))
  apply Fork.IsLimit.mk' _
  intro s
  obtain ⟨a, ha⟩ := Fork.IsLimit.lift' (equalizerIsEqualizer f.hom g.hom) s.ι.hom
    (congrArg Bimod.Hom.hom s.condition)
  change a ≫ i = _ at ha
  let b : s.pt ⟶ K := {
    hom := a
    left_act_hom := by
      change _ = _ ≫ l
      rw [← cancel_mono i, Category.assoc, ha, s.ι.left_act_hom, Category.assoc, hl,
        ← Category.assoc, ← whiskerLeft_comp, ha]
    right_act_hom := by
      change _ = _ ≫ r
      rw [← cancel_mono i, Category.assoc, ha, s.ι.right_act_hom, Category.assoc, hr,
        ← Category.assoc, ← comp_whiskerRight, ha] }
  refine ⟨b, Bimod.hom_ext _ _ ha, fun {_} hm => Bimod.hom_ext _ _ ?_⟩
  exact (cancel_mono i).mp ((congrArg Bimod.Hom.hom hm).trans ha.symm)

variable [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z)]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorRight Z)]

private theorem forgetCoequalizer :
    PreservesColimit (parallelPair f g) (Bimod.forget (B := S) R) := by
  let p := coequalizer.π f.hom g.hom
  have hp : f.hom ≫ p = g.hom ≫ p := coequalizer.condition _ _
  obtain ⟨l, hl⟩ := Cofork.IsColimit.desc'
    (isColimitOfHasCoequalizerOfPreservesColimit (tensorLeft R.X) f.hom g.hom)
    (N.actLeft ≫ p) (by
      change R.X ◁ f.hom ≫ _ = R.X ◁ g.hom ≫ _
      rw [← f.left_act_hom_assoc, ← g.left_act_hom_assoc, hp])
  obtain ⟨r, hr⟩ := Cofork.IsColimit.desc'
    (isColimitOfHasCoequalizerOfPreservesColimit (tensorRight S.X) f.hom g.hom)
    (N.actRight ≫ p) (by
      change f.hom ▷ S.X ≫ _ = g.hom ▷ S.X ≫ _
      rw [← f.right_act_hom_assoc, ← g.right_act_hom_assoc, hp])
  change R.X ◁ p ≫ l = _ at hl
  change p ▷ S.X ≫ r = _ at hr
  have epL (Z : C) : Epi (Z ◁ p) := (tensorLeft Z).map_epi p
  have epR (Z : C) : Epi (p ▷ Z) := (tensorRight Z).map_epi p
  let K : Bimod R S := {
    X := coequalizer f.hom g.hom
    actLeft := l
    actRight := r
    one_actLeft := by
      rw [← cancel_epi ((𝟙_ C) ◁ p), whisker_exchange_assoc, hl, N.one_actLeft_assoc,
        leftUnitor_naturality]
    actRight_one := by
      rw [← cancel_epi (p ▷ (𝟙_ C)), ← whisker_exchange_assoc, hr, N.actRight_one_assoc,
        rightUnitor_naturality]
    left_assoc := by
      rw [← cancel_epi ((R.X ⊗ R.X) ◁ p), whisker_exchange_assoc, hl, N.left_assoc_assoc,
        associator_naturality_right_assoc, ← Category.assoc (R.X ◁ R.X ◁ p),
        ← whiskerLeft_comp, hl, whiskerLeft_comp, Category.assoc, hl]
    right_assoc := by
      rw [← cancel_epi (p ▷ (S.X ⊗ S.X)), ← whisker_exchange_assoc, hr, N.right_assoc_assoc,
        associator_inv_naturality_left_assoc, ← Category.assoc (p ▷ S.X ▷ S.X),
        ← comp_whiskerRight, hr, comp_whiskerRight, Category.assoc, hr]
    middle_assoc := by
      have : Epi ((R.X ◁ p) ▷ S.X) := (tensorRight S.X).map_epi _
      rw [← cancel_epi ((R.X ◁ p) ▷ S.X), ← Category.assoc, ← comp_whiskerRight, hl,
        comp_whiskerRight, Category.assoc, hr, N.middle_assoc_assoc,
        associator_naturality_middle_assoc, ← Category.assoc (R.X ◁ p ▷ S.X),
        ← whiskerLeft_comp, hr, whiskerLeft_comp, Category.assoc, hl] }
  let q : N ⟶ K := ⟨p, hl.symm, hr.symm⟩
  have hq : f ≫ q = g ≫ q := Bimod.hom_ext _ _ hp
  refine preservesColimit_of_preserves_colimit_cocone (t := Cofork.ofπ q hq) ?_
    ((isColimitMapCoconeCoforkEquiv _ hq).symm (coequalizerIsCoequalizer f.hom g.hom))
  apply Cofork.IsColimit.mk' _
  intro s
  obtain ⟨a, ha⟩ := Cofork.IsColimit.desc' (coequalizerIsCoequalizer f.hom g.hom) s.π.hom
    (congrArg Bimod.Hom.hom s.condition)
  change p ≫ a = _ at ha
  let b : K ⟶ s.pt := {
    hom := a
    left_act_hom := by
      change l ≫ _ = _
      rw [← cancel_epi (R.X ◁ p), ← Category.assoc, hl, Category.assoc, ha, s.π.left_act_hom,
        ← Category.assoc, ← whiskerLeft_comp, ha]
    right_act_hom := by
      change r ≫ _ = _
      rw [← cancel_epi (p ▷ S.X), ← Category.assoc, hr, Category.assoc, ha, s.π.right_act_hom,
        ← Category.assoc, ← comp_whiskerRight, ha] }
  refine ⟨b, Bimod.hom_ext _ _ ha, fun {_} hm => Bimod.hom_ext _ _ ?_⟩
  exact (cancel_epi p).mp ((congrArg Bimod.Hom.hom hm).trans ha.symm)

end BimoduleLimits

private theorem forgetExact {Z : TopCat.{0}}
    [HasSheafify (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)]
    [CompactSheafSource ℂ Z] [C : IndSpaceSource Z] (R S : Mon (IndSheaf ℂ Z)) :
    PreservesFiniteLimits (Bimod.forget (B := S) R) ∧
    PreservesFiniteColimits (Bimod.forget (B := S) R) := by
  let U := Bimod.forget (B := S) R
  have : U.Additive := ⟨fun {_ _ f g} => C.moduleCalculus.hom_add R S f g⟩
  have : ∀ {M N : Bimod R S} (f : M ⟶ N), PreservesLimit (parallelPair f 0) U :=
    fun f => forgetEqualizer f 0
  have : ∀ {M N : Bimod R S} (f : M ⟶ N), PreservesColimit (parallelPair f 0) U :=
    fun f => forgetCoequalizer f 0
  exact ⟨U.preservesFiniteLimits_of_preservesKernels,
    U.preservesFiniteColimits_of_preservesCokernels⟩

private theorem forgetReflectsIso {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (R S : Mon C) : (Bimod.forget (B := S) R).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    change IsIso f.hom at hf
    exact (Bimod.isoOfIso (P := M) (Q := N) (asIso f.hom) f.left_act_hom f.right_act_hom).isIso_hom

open MathlibExt.CategoryTheory.NativeRingedAdjointImageModels

private theorem derivedComparison {A B : Type 1} [Category.{0} A] [Category.{0} B]
    [Abelian A] [Abelian B] (F : A ⥤ B) [F.Additive] [F.PreservesHomology]
    (D : RightDerivationSource F) (L : CochainComplex A ℤ) :
    Nonempty ((derivedImage F D).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L)) := by
  have := D.hasDerived
  let W := HomologicalComplex.quasiIso A (.up ℤ)
  let η := (unaryBeforeDeriving F).totalRightDerivedUnit DerivedCategory.Q W
  have h : W.IsInvertedBy (unaryBeforeDeriving F) := by
    intro K K' f (hf : QuasiIso f)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso B
      ((F.mapHomologicalComplex (.up ℤ)).map f)).mpr inferInstance
  have : IsIso η := Functor.isIso_of_isRightDerivedFunctor_of_inverts
    ((unaryBeforeDeriving F).totalRightDerived DerivedCategory.Q W) η h
  exact ⟨(asIso (η.app L)).symm⟩

private theorem boundedRepresentative {A B : Type 1} [Category.{0} A] [Category.{0} B]
    [Abelian A] [Abelian B] (U : A ⥤ B) [U.Additive]
    (K : (IsBoundedDerived A).FullSubcategory) :
    ∃ L : CochainComplex A ℤ, Nonempty (K.obj ≅ DerivedCategory.Q.obj L) ∧
      IsBoundedDerived B (DerivedCategory.Q.obj ((U.mapHomologicalComplex (.up ℤ)).obj L)) := by
  obtain ⟨a, b, h⟩ := K.property
  have : K.obj.IsGE a := (DerivedCategory.isGE_iff K.obj a).mpr fun i hi => h i (.inl hi)
  have : K.obj.IsLE b := (DerivedCategory.isLE_iff K.obj b).mpr fun i hi => h i (.inr hi)
  obtain ⟨L, _, _, e⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE K.obj a b
  refine ⟨L, e, a, b, fun i hi => ?_⟩
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ a i hi
  · exact DerivedCategory.isZero_of_isLE _ b i hi

private theorem rightDerivedSquare {A B C D : Type 1}
    [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    (F : A ⥤ B) (G : C ⥤ D) (U : A ⥤ C) (V : B ⥤ D)
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] [V.ReflectsIsomorphisms]
    [G.PreservesHomology] (e : F ⋙ V ≅ U ⋙ G)
    (DF : RightDerivationSource F) (DG : RightDerivationSource G)
    (K : (IsBoundedDerived A).FullSubcategory) :
    ∃ L : (IsBoundedDerived C).FullSubcategory, Nonempty ((derivedImage G DG).obj L.obj ≅
      V.mapDerivedCategory.obj ((derivedImage F DF).obj K.obj)) := by
  have := G.preservesFiniteLimits_of_preservesHomology
  have := G.preservesFiniteColimits_of_preservesHomology
  have := preservesFiniteLimits_of_natIso e.symm
  have := preservesFiniteColimits_of_natIso e.symm
  have := preservesFiniteLimits_of_reflects_of_preserves F V
  have := preservesFiniteColimits_of_reflects_of_preserves F V
  obtain ⟨L, ⟨i⟩, hL⟩ := boundedRepresentative U K
  obtain ⟨a⟩ := derivedComparison F DF L
  obtain ⟨b⟩ := derivedComparison G DG ((U.mapHomologicalComplex (.up ℤ)).obj L)
  refine ⟨⟨_, hL⟩, ⟨b ≪≫ ?_⟩⟩
  exact DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex e.symm (.up ℤ)).app L) ≪≫
    (V.mapDerivedCategoryFactors.app ((F.mapHomologicalComplex (.up ℤ)).obj L)).symm ≪≫
    V.mapDerivedCategory.mapIso (((derivedImage F DF).mapIso i ≪≫ a).symm)

open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests in
private theorem boundaryExact (B : BorderedRealSpaceModels.BorderedSpace)
    [CompactSheafSource ℂ (boundarySpace B)] [CompactSheafSource ℂ B.ambient]
    (P : ProperSource ℂ (boundaryInclusion B)) :
    letI := P.additive
    (indProperImage ℂ (boundaryInclusion B) P.compact P.ind).PreservesHomology := by
  have := P.additive
  obtain ⟨hl, hc⟩ := compact_exact ℂ (boundaryInclusion B) P.compact
    (boundaryInclusion_proper B).isClosedMap Subtype.val_injective
  have := P.ind.hasKan
  have : (indProperImage ℂ (boundaryInclusion B) P.compact P.ind).IsLeftKanExtension
      (compactPushforwardUnit ℂ (boundaryInclusion B) P.compact P.ind) := by
    unfold indProperImage compactPushforwardUnit
    infer_instance
  exact ind_exact (compactPushforward ℂ (boundaryInclusion B) P.compact) _
    (compactPushforwardUnit ℂ (boundaryInclusion B) P.compact P.ind)

section IndComposition

open IndSheafKanExtensions IndSheafCoefficientModels
open IndSheafSourceRequestsActualIndProperImageAdditive
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]

private def extensionCocone {I : Type} [SmallCategory I] [IsFiltered I]
    (A : I ⥤ C) {G : C ⥤ Ind D} (T : Ind C ⥤ Ind D) (u : G ⟶ Ind.yoneda ⋙ T) :
    Cocone (A ⋙ G) :=
  ((Functor.LeftExtension.mk T u).coconeAt (colimit (A ⋙ Ind.yoneda))).whisker
    ((colimit.cocone (A ⋙ Ind.yoneda)).toCostructuredArrow ⋙
      CostructuredArrow.pre A Ind.yoneda _)

private def extensionColimit {I : Type} [SmallCategory I] [IsFiltered I]
    (A : I ⥤ C) {G : C ⥤ Ind D} (T : Ind C ⥤ Ind D) (u : G ⟶ Ind.yoneda ⋙ T)
    [T.IsLeftKanExtension u] : IsColimit (extensionCocone A T u) := by
  have := hasPointwiseLeftKanExtension_ind_yoneda G
  have := final_stage A
  exact (Functor.Final.isColimitWhiskerEquiv _ _).symm
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension T u _)

private theorem extensionComp (F : C ⥤ D) (G : D ⥤ Ind E)
    (T : Ind C ⥤ Ind D) (U : Ind D ⥤ Ind E)
    (u : F ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T) (v : G ⟶ Ind.yoneda ⋙ U)
    [T.IsLeftKanExtension u] [U.IsLeftKanExtension v] :
    (T ⋙ U).IsLeftKanExtension (L := Ind.yoneda) (F := F ⋙ G)
      (Functor.whiskerLeft F v ≫ Functor.whiskerRight u U) := by
  let w : F ⋙ G ⟶ Ind.yoneda ⋙ T ⋙ U := Functor.whiskerLeft F v ≫ Functor.whiskerRight u U
  let W := Functor.LeftExtension.mk (T ⋙ U) w
  suffices h : W.IsPointwiseLeftKanExtension from h.isLeftKanExtension
  intro X
  let A := X.presentation.F
  apply W.isPointwiseLeftKanExtensionAtOfIso' _ (Ind.colimitPresentationCompYoneda X)
  have := final_stage A
  apply (Functor.Final.isColimitWhiskerEquiv
    ((colimit.cocone (A ⋙ Ind.yoneda)).toCostructuredArrow ⋙
      CostructuredArrow.pre A Ind.yoneda _) _).toFun
  let e := (colimit.isColimit ((A ⋙ F) ⋙ Ind.yoneda)).coconePointUniqueUpToIso
    (extensionColimit A T u)
  change IsColimit (extensionCocone A (T ⋙ U) w)
  refine IsColimit.ofIsoColimit (extensionColimit (A ⋙ F) U v) (Cocone.ext (U.mapIso e) ?_)
  intro i
  change (v.app (F.obj (A.obj i)) ≫ U.map (colimit.ι ((A ⋙ F) ⋙ Ind.yoneda) i)) ≫
    U.map e.hom = (v.app (F.obj (A.obj i)) ≫ U.map (u.app (A.obj i))) ≫
      U.map (T.map (colimit.ι (A ⋙ Ind.yoneda) i))
  have he : colimit.ι ((A ⋙ F) ⋙ Ind.yoneda) i ≫ e.hom =
      u.app (A.obj i) ≫ T.map (colimit.ι (A ⋙ Ind.yoneda) i) :=
    (colimit.isColimit _).fac (extensionCocone A T u) i
  rw [Category.assoc, ← U.map_comp, he, U.map_comp, Category.assoc]

private def compactYoneda (Y : TopCat.{0}) (H : OrdinaryIndSource ℂ Y) :
    Ind.yoneda ≅ compactAsOrdinary ℂ Y ⋙ ordinaryToInd ℂ Y H := by
  let J := (Functor.whiskeringRight (CompactSheaf ℂ Y) _ _).obj (Ind.inclusion (CompactSheaf ℂ Y))
  apply J.preimageIso
  refine Ind.yonedaCompInclusion ≪≫ ?_ ≪≫
    (Functor.isoWhiskerLeft (compactAsOrdinary ℂ Y) (ordinaryToIndCompInclusion ℂ Y H)).symm
  exact NatIso.ofComponents (fun F => NatIso.ofComponents (fun G =>
    (Equiv.toIso (show (G.unop ⟶ F) ≃ (G.unop.obj ⟶ F.obj) from
      ⟨fun p => p.hom, fun p => ObjectProperty.homMk p, fun _ => rfl, fun _ => rfl⟩)))
    (by intros; rfl)) (by intros; rfl)

private theorem compactPullback {X Y : TopCat.{0}} (f : Y ⟶ X) (hf : IsProperMap f)
    (F : CompactSheaf ℂ X) :
    IsCompactSupported ℂ Y ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).obj F.obj) := by
  apply IsCompact.of_isClosed_subset (hf.isCompact_preimage
    (show IsCompact (ordinarySupport ℂ X F.obj) from F.property)) isClosed_closure
  apply (ordinarySupport_subset_iff ℂ Y _ (isClosed_closure.preimage hf.continuous)).mpr
  intro y hy
  have h := (ordinarySupport_subset_iff ℂ X F.obj isClosed_closure).mp Set.Subset.rfl (f y) hy
  let P := (TopCat.Presheaf.pullback (ModuleCat.{0} ℂ) f).obj F.obj.presheaf
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) y
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y _ P
  exact h.of_iso (((TopCat.Sheaf.forget _ Y ⋙ S).mapIso
    ((TopCat.Sheaf.pullbackIso (ModuleCat.{0} ℂ) f).app F.obj)) ≪≫
    (asIso (S.map (toSheafify (Opens.grothendieckTopology Y) P))).symm ≪≫
    (TopCat.Presheaf.stalkPullbackIso (ModuleCat.{0} ℂ) f F.obj.presheaf y).symm)

private def inverseComp {X Y Z : TopCat.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (hf : IsProperMap f)
    (A : OrdinaryIndSource ℂ Y) (B : OrdinaryIndSource ℂ Z)
    (I : IndInverseImageSource ℂ f A) (J : IndInverseImageSource ℂ g B)
    (K : IndInverseImageSource ℂ (g ≫ f) B) :
    indInverseImage ℂ f A I ⋙ indInverseImage ℂ g B J ≅ indInverseImage ℂ (g ≫ f) B K := by
  let F := ObjectProperty.lift (IsCompactSupported ℂ Y)
    (compactAsOrdinary ℂ X ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f) (compactPullback f hf)
  let e : F ⋙ Ind.yoneda ≅ inverseImageGenerators ℂ f A :=
    Functor.isoWhiskerLeft F (compactYoneda Y A)
  let a {P Q : TopCat.{0}} (p : P ⟶ Q) :=
    TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) p
  let i : TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) g ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) (g ≫ f) :=
    ((a f).comp (a g)).leftAdjointUniq (TopCat.Sheaf.pullbackPushforwardAdjunction _ (g ≫ f))
  let d : F ⋙ inverseImageGenerators ℂ g B ≅ inverseImageGenerators ℂ (g ≫ f) B :=
    Functor.isoWhiskerLeft (compactAsOrdinary ℂ X) (Functor.isoWhiskerRight i (ordinaryToInd ℂ Z B))
  have := indInverseImage_isLeftKanExtension ℂ f A I
  have := indInverseImage_isLeftKanExtension ℂ g B J
  have := indInverseImage_isLeftKanExtension ℂ (g ≫ f) B K
  let u := e.hom ≫ inverseImageGeneratorUnit ℂ f A I
  let v := inverseImageGeneratorUnit ℂ g B J
  have := extensionComp F _ _ _ u v
  exact Functor.leftKanExtensionUniqueOfIso (L := Ind.yoneda)
    (indInverseImage ℂ f A I ⋙ indInverseImage ℂ g B J)
    (Functor.whiskerLeft F v ≫ Functor.whiskerRight u (indInverseImage ℂ g B J)) d _
      (inverseImageGeneratorUnit ℂ (g ≫ f) B K)

end IndComposition

private theorem exactInverseSquare {A B C D E : Type 1}
    [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    (F : A ⥤ B) (H : B ⥤ C) (G : D ⥤ E) (U : A ⥤ D) (V : C ⥤ E)
    [F.Additive] [H.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e : (F ⋙ H) ⋙ V ≅ U ⋙ G) (EF : ExactImageSource F) (EH : ExactImageSource H)
    (EG : ExactImageSource G) (K : (IsBoundedDerived A).FullSubcategory) :
    ∃ L : (IsBoundedDerived D).FullSubcategory, Nonempty ((derivedExactImage G EG).obj L.obj ≅
      V.mapDerivedCategory.obj
        ((derivedExactImage H EH).obj ((derivedExactImage F EF).obj K.obj))) := by
  obtain ⟨L, ⟨i⟩, hL⟩ := boundedRepresentative U K
  let a := (derivedExactImage F EF).mapIso i ≪≫
    (Localization.fac _ EF.inverts DerivedCategory.Q).app L
  let b := (derivedExactImage H EH).mapIso a ≪≫
    (Localization.fac _ EH.inverts DerivedCategory.Q).app ((F.mapHomologicalComplex (.up ℤ)).obj L)
  refine ⟨⟨_, hL⟩, ⟨(Localization.fac _ EG.inverts DerivedCategory.Q).app
    ((U.mapHomologicalComplex (.up ℤ)).obj L) ≪≫ ?_⟩⟩
  exact DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex e.symm (.up ℤ)).app L) ≪≫
    (V.mapDerivedCategoryFactors.app (((F ⋙ H).mapHomologicalComplex (.up ℤ)).obj L)).symm ≪≫
    V.mapDerivedCategory.mapIso b.symm

private def inverseUnderlying {X Y : TopCat.{0}} (f : Y ⟶ X)
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)]
    [HasSheafify (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)]
    [CompactSheafSource ℂ X] [CompactSheafSource ℂ Y] [IndSpaceSource X] [IndSpaceSource Y]
    (I : InverseMonoidalSource f) (R : Mon (IndSheaf ℂ X)) (S : IndModuleInverseSource f I R) :
    indModuleInverse f I R S ⋙ Bimod.forget (B := Mon.trivial _) (inverseRing f I R) ≅
      Bimod.forget (B := Mon.trivial _) R ⋙ originalInverse f I := by
  let := I.braided
  exact Functor.isoWhiskerLeft S.mapping.functor S.normalize.underlying ≪≫ S.mapping.underlying

open scoped Manifold ContDiff

variable [∀ Z : TopCat.{0}, HasSheafify (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)]
  (n : ℕ) (X : Type) [TopologicalSpace X]
  [ChartedSpace (TemperedDistributionSectionModels.ComplexCoordinates n) X]
  [IsManifold 𝓘(ℂ, TemperedDistributionSectionModels.ComplexCoordinates n) ∞ X]
  [HasSheafify (Opens.grothendieckTopology X) RingCat.{0}]
  [CompactSheafSource ℂ (TopCat.of X)] [IndSpaceSource (TopCat.of X)]
  [DifferentialBetaSource X (analyticCoefficients n X)]
  [CompactSheafSource ℂ (ProductSpace X)] [IndSpaceSource (ProductSpace X)]
  [CompactSheafSource ℂ (enhancedSpace (TopCat.of X)).ambient]
  [IndSpaceSource (enhancedSpace (TopCat.of X)).ambient]
  [CompactSheafSource ℂ (boundarySpace (enhancedSpace (TopCat.of X)))]
  [IndSpaceSource (boundarySpace (enhancedSpace (TopCat.of X)))]
  (Real : RealProjectiveMapSource) (First : InverseMonoidalSource (xProjection X))
  (Graph : InverseMonoidalSource (realGraphInclusion (TopCat.of X) Real))
  (Geometry : EnhancedModuleGeometrySource n X Real First Graph)
  (Boundary : ProperSource ℂ (boundaryInclusion (enhancedSpace (TopCat.of X))))
  (Projection : InverseSource ℂ (baseProjection (TopCat.of X)))
  [(Bimod.forget (B := KY X) (RY n X Real First Graph)).Additive]
  (ModuleExact : ExactCoefficientSource (RY n X Real First Graph) (KY X))
  (ModuleBounded : BoundedCoefficientSource (RY n X Real First Graph) (KY X) ModuleExact)

private theorem boundaryCoefficients (K : BoundedModules
    (inverseRing (boundaryInclusion (enhancedSpace (TopCat.of X))) Geometry.boundaryInverse
      (RY n X Real First Graph))
    (Mon.trivial (IndSheaf ℂ (boundarySpace (enhancedSpace (TopCat.of X)))))) :
    letI := Boundary.additive
    boundaryImage ℂ (enhancedSpace (TopCat.of X)) Boundary.compact Boundary.ind Boundary.derived
      ((derivedCoefficients (RY n X Real First Graph) (KY X) ModuleExact).obj
        ((nativeBoundaryImage n X Real First Graph Geometry).obj K).obj) := by
  let B := enhancedSpace (TopCat.of X)
  let R := RY n X Real First Graph
  let R' := inverseRing (boundaryInclusion B) Geometry.boundaryInverse R
  let S := Mon.trivial (IndSheaf ℂ (boundarySpace B))
  let U := Bimod.forget (B := S) R'
  let V := Bimod.forget (B := KY X) R
  let F := originalRingedProper (boundaryInclusion B) Geometry.boundaryInverse
    Geometry.boundaryProper Geometry.boundaryAdjunction R Geometry.boundaryImage
  let G := indProperImage ℂ (boundaryInclusion B) Boundary.compact Boundary.ind
  obtain ⟨hl, hc⟩ := forgetExact R' S
  obtain ⟨hl', hc'⟩ := forgetExact R (KY X)
  have := forgetReflectsIso R (KY X)
  have : U.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ hl
  have := Boundary.additive
  have := Geometry.boundaryAdditive
  let : (originalInverse (boundaryInclusion B) Geometry.boundaryInverse).Braided :=
    imageInverseBraided _ Geometry.boundaryInverse
  have := boundaryExact B Boundary
  exact rightDerivedSquare F G U V Geometry.boundaryImage.actual.underlying
    Geometry.boundaryDerivation ⟨Boundary.derived.hasDerived⟩ K

private theorem baseCoefficients
    (K : BoundedModules (BaseDX n X) (Mon.trivial (IndSheaf ℂ (TopCat.of X)))) :
    letI := Projection.additive
    baseImage ℂ (TopCat.of X) Projection.ordinary Projection.ind Projection.exact
      ((derivedCoefficients (RY n X Real First Graph) (KY X) ModuleExact).obj
        ((nativeBaseInverse n X Real First Graph Geometry).obj K).obj) := by
  let f := xProjection X
  let g := realGraphInclusion (TopCat.of X) Real
  let F := indModuleInverse f First (BaseDX n X) Geometry.firstImage
  let H := indModuleInverse g Graph (ProductInverseDX n X First) Geometry.graphImage
  let U := Bimod.forget (B := Mon.trivial _) (BaseDX n X)
  let V := Bimod.forget (B := KY X) (RY n X Real First Graph)
  let G := indInverseImage ℂ (baseProjection (TopCat.of X)) Projection.ordinary Projection.ind
  have hf : IsProperMap f := isProperMap_fst_of_compactSpace
  let e : (F ⋙ H) ⋙ V ≅ U ⋙ G :=
    Functor.isoWhiskerLeft F (inverseUnderlying g Graph _ Geometry.graphImage) ≪≫
    Functor.isoWhiskerRight (inverseUnderlying f First _ Geometry.firstImage)
      (originalInverse g Graph) ≪≫
    Functor.isoWhiskerLeft U (inverseComp f g hf First.ordinary Graph.ordinary
      First.inverse Graph.inverse Projection.ind)
  have := Geometry.firstAdditive
  have := Geometry.graphAdditive
  have := Projection.additive
  have : U.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
    (forgetExact (BaseDX n X) (Mon.trivial _)).1
  obtain ⟨hl, hc⟩ := forgetExact (RY n X Real First Graph) (KY X)
  exact exactInverseSquare F H G U V e Geometry.firstExact Geometry.graphExact
    ⟨Projection.exact.inverts⟩ K

/-- The coefficient functor descends to the enhanced $\mathcal{D}$-module quotient. Let $X$ be a
Hausdorff complex manifold of dimension $n$, with the given interface data, among them the enhanced
module geometry `Geometry`, the boundary proper image `Boundary`, the base inverse image
`Projection`, and the exactness `ModuleExact` and boundedness `ModuleBounded` of forgetting the
module structure. Then the functor `moduleCoefficientQuotientInput`, from bounded objects of the
derived category of modules over `RY` (bimodules over `RY` and the trivial monoid `KY`) in
ind-sheaves on the ambient space of the enhanced space of $X$ to the enhanced category of
ind-sheaves, which forgets the module structure and then applies the enhanced quotient, inverts
every morphism whose cone lies in the smallest triangulated subcategory closed under isomorphisms
that contains the boundary proper images `nativeBoundaryImage` and the inverse images from the base
`nativeBaseInverse`. -/
public theorem native_module_coefficients_descend :
    ModuleCoefficientQuotientSource (RY n X Real First Graph) (KY X)
      (nativeBoundaryImage n X Real First Graph Geometry)
      (nativeBaseInverse n X Real First Graph Geometry)
      (moduleCoefficientQuotientInput n X Real First Graph Boundary Projection
        ModuleExact ModuleBounded) := by
  let R := RY n X Real First Graph
  let U := Bimod.forget (B := KY X) R
  obtain ⟨hl, hc⟩ := forgetExact R (KY X)
  let F := U.mapDerivedCategory
  have := Boundary.additive
  have := Projection.additive
  let P := enhancedNull ℂ (TopCat.of X) Boundary.compact Boundary.ind Boundary.derived
    Projection.ordinary Projection.ind Projection.exact
  have h : moduleNullEnvelope R (KY X) (nativeBoundaryImage n X Real First Graph Geometry)
      (nativeBaseInverse n X Real First Graph Geometry) ≤ P.inverseImage F := by
    intro A hA
    apply hA _ inferInstance inferInstance
    rintro L (⟨K, ⟨e⟩⟩ | ⟨K, ⟨e⟩⟩)
    · apply (P.inverseImage F).prop_of_iso e
      exact nullEnvelope_contains ℂ (TopCat.of X) _ _
        (Or.inl (boundaryCoefficients n X Real First Graph Geometry Boundary ModuleExact K))
    · apply (P.inverseImage F).prop_of_iso e
      exact nullEnvelope_contains ℂ (TopCat.of X) _ _
        (Or.inr (baseCoefficients n X Real First Graph Geometry Projection ModuleExact K))
  constructor
  intro A B f hf
  let W := enhancedSourceWeak ℂ (TopCat.of X) Boundary Projection
  apply Localization.inverts W.Q W
    ((boundedCoefficients R (KY X) ModuleExact ModuleBounded).map f)
  exact (P.inverseImage_trW_iff F f.hom).mp (ObjectProperty.trW_monotone h _ hf)

end WantedExt.AlgebraicGeometry.NativeKernelHomECompatibilityWanted
