/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# Sheaves of modules on the chart site of an algebraic space

Given the native chart restriction system and a representably étale chart that is
epimorphic as an fppf sheaf map, restriction to this chart is faithful. The category
of sheaves of modules on the chart site is Grothendieck abelian in the universe of
the section modules.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u
variable {X : SourceSpace.{u}}

private theorem repExt {B : Scheme.{u}} {F : FppfSheaf.{u}} (a b : represented.obj B ⟶ F)
    (h : a.hom.app (op B) (ULift.up (𝟙 B)) = b.hom.app (op B) (ULift.up (𝟙 B))) : a = b := by
  apply Sheaf.hom_ext
  ext ⟨Z⟩ ⟨f⟩
  have ha := ConcreteCategory.congr_hom (a.hom.naturality f.op)
    (show (represented.obj B).obj.obj (op B) from ULift.up (𝟙 B))
  have hb := ConcreteCategory.congr_hom (b.hom.naturality f.op)
    (show (represented.obj B).obj.obj (op B) from ULift.up (𝟙 B))
  simp only [ConcreteCategory.comp_apply, h] at ha hb
  change a.hom.app (op Z) (ULift.up f) = b.hom.app (op Z) (ULift.up f)
  have he : (represented.obj B).obj.map f.op (ULift.up (𝟙 B)) = ULift.up f :=
    congrArg ULift.up (Category.comp_id f)
  rw [← he, ha, hb]

private theorem surj {U V : EtaleChart X} [Epi U.map] (W : SchemeFibreModel U.map V.map) :
    Function.Surjective W.snd := by
  have := (Sheaf.isLocallySurjective_iff_epi U.map).mpr inferInstance
  let s := V.map.hom.app (op V.scheme) (ULift.up (𝟙 V.scheme))
  have hs := Presheaf.imageSieve_mem Scheme.fppfTopology U.map.hom (U := op V.scheme) s
  have le : Scheme.fppfTopology ≤ Scheme.grothendieckTopology @Flat := by
    apply Precoverage.toGrothendieck_mono
    rw [Scheme.fppfPrecoverage_eq_inf]
    exact inf_le_left
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology (le _ hs)
  intro x
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨⟨a⟩, ha⟩ := h𝒰 _ _ (Presieve.ofArrows.mk i)
  have h : represented.map a ≫ U.map = represented.map (𝒰.f i) ≫ V.map := by
    apply repExt
    change U.map.hom.app _ (ULift.up (𝟙 _ ≫ a)) = V.map.hom.app _ (ULift.up (𝟙 _ ≫ 𝒰.f i))
    have e := ConcreteCategory.congr_hom (V.map.hom.naturality (𝒰.f i).op)
      (show (represented.obj V.scheme).obj.obj (op V.scheme) from ULift.up (𝟙 V.scheme))
    change V.map.hom.app _ (ULift.up (𝒰.f i ≫ 𝟙 _)) = X.sheaf.obj.map (𝒰.f i).op s at e
    rw [Category.id_comp, Category.id_comp]
    rw [Category.comp_id] at e
    exact ha.trans e.symm
  let := W.comparison_iso
  let g := pullback.lift (represented.map a) (represented.map (𝒰.f i)) h ≫ inv W.comparison
  have e : represented.preimage g ≫ W.snd = 𝒰.f i := by
    apply represented.map_injective
    rw [Functor.map_comp, represented.map_preimage,
      show represented.map W.snd = W.comparison ≫ pullback.snd U.map V.map from
        (pullback.lift_snd ..).symm]
    simp only [g, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]
  exact ⟨(represented.preimage g) y, congrArg (fun f : 𝒰.X i ⟶ V.scheme => f y) e⟩

private theorem etaleFst {U V : EtaleChart X} (W : SchemeFibreModel U.map V.map) : Etale W.fst := by
  obtain ⟨W', h⟩ := V.etale U.scheme U.map
  let := W.comparison_iso
  let := W'.comparison_iso
  let e := asIso W.comparison ≪≫ pullbackSymmetry U.map V.map ≪≫ (asIso W'.comparison).symm
  let a := represented.preimageIso e
  have ha : a.hom ≫ W'.snd = W.fst := by
    apply represented.map_injective
    rw [Functor.map_comp, show represented.map a.hom = e.hom from represented.map_preimage _,
      show represented.map W'.snd = W'.comparison ≫ pullback.snd V.map U.map from
        (pullback.lift_snd ..).symm]
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id_assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst ..
  rw [← ha]
  infer_instance

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} [SourceTheory.{u}]
  (R : ChartRestrictionSystem O)

private theorem reindex_eq (V : EtaleChart X) (B : Scheme.{u}) (f : B ⟶ V.scheme) (hf : Etale f)
    (W : EtaleChart X) (h : W.scheme = B) (hm : HEq W.map (represented.map f ≫ V.map)) :
    (R.chart X V).reindex.obj (MorphismProperty.Over.mk ⊤ f hf) = W := by
  let Z : V.scheme.Etale := MorphismProperty.Over.mk ⊤ f hf
  have hs : ((R.chart X V).reindex.obj Z).scheme = W.scheme :=
    ((R.chart X V).scheme_eq Z).trans h.symm
  have he := ((R.chart X V).object_map Z).trans hm.symm
  suffices ∀ (Y W : EtaleChart X), Y.scheme = W.scheme → HEq Y.map W.map → Y = W from
    this _ _ hs he
  rintro ⟨Y, a, _⟩ ⟨W, b, _⟩ (hYW : Y = W) hab
  subst W
  cases eq_of_heq hab
  rfl

include R in
private theorem reindex_epi (U : EtaleChart X) [Epi U.map] [IsAffine U.scheme] :
    ∃ B : AffineSourceChart X, Epi B.chart.map := by
  let Z : U.scheme.Etale := MorphismProperty.Over.mk ⊤ U.scheme.isoSpec.inv (by infer_instance)
  let W := (R.chart X U).reindex.obj Z
  refine ⟨⟨W, _, (R.chart X U).scheme_eq Z⟩, ?_⟩
  have he := (R.chart X U).object_map Z
  have hepi : Epi (represented.map Z.hom ≫ U.map) := by
    change Epi (represented.map U.scheme.isoSpec.inv ≫ U.map)
    infer_instance
  exact (show ∀ {B B' : Scheme.{u}} (a : represented.obj B ⟶ X.sheaf)
      (b : represented.obj B' ⟶ X.sheaf), B = B' → HEq a b → Epi b → Epi a from by
        rintro B _ a b rfl h
        cases eq_of_heq h
        exact id) W.map _ ((R.chart X U).scheme_eq Z) he hepi

private abbrev onChart {M N : Modules X} (a : M ⟶ N) (V : EtaleChart X) :=
  ((SheafOfModules.toSheaf (structureRing X)).map a).hom.app (op V)

private abbrev atChart (V : EtaleChart X) :=
  chartModuleRestriction (R.chart X V) ⋙ SheafOfModules.toSheaf (etaleStructureRing O V.scheme)

private theorem onChart_eq_iff (V : EtaleChart X) {M N : Modules X} (a b : M ⟶ N)
    (Z : V.scheme.Etale) :
    ((atChart R V).map a).hom.app (op Z) = ((atChart R V).map b).hom.app (op Z) ↔
      onChart a ((R.chart X V).reindex.obj Z) = onChart b ((R.chart X V).reindex.obj Z) := Iff.rfl

private theorem restrict_faithful (U : EtaleChart X) [Epi U.map] : (atChart R U).Faithful := by
  constructor
  intro M N a b hab
  apply (SheafOfModules.toSheaf (structureRing X)).map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨V⟩ := V
  obtain ⟨W, hW⟩ := U.etale V.scheme V.map
  let Y : U.scheme.Etale := MorphismProperty.Over.mk ⊤ W.fst (etaleFst W)
  let Z : V.scheme.Etale := MorphismProperty.Over.mk ⊤ W.snd hW
  let I : V.scheme.Etale := MorphismProperty.Over.mk ⊤ (𝟙 V.scheme) (by infer_instance)
  let f : Z ⟶ I := MorphismProperty.Over.homMk W.snd (Category.comp_id _)
  have hf : Sieve.ofArrows (fun _ : Unit => Z) (fun _ => f) ∈ V.scheme.smallEtaleTopology I := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    simpa only [Set.iUnion_const] using! (surj W).range_eq
  have he : (R.chart X V).reindex.obj Z = (R.chart X U).reindex.obj Y :=
    reindex_eq R V _ W.snd hW _ ((R.chart X U).scheme_eq Y)
      (((R.chart X U).object_map Y).trans (heq_of_eq W.commutes))
  have ha : ((atChart R V).map a).hom.app (op Z) = ((atChart R V).map b).hom.app (op Z) := by
    rw [onChart_eq_iff, he, ← onChart_eq_iff, hab]
  have hi : (R.chart X V).reindex.obj I = V :=
    reindex_eq R V _ (𝟙 V.scheme) (by infer_instance) V rfl (heq_of_eq (by simp))
  change onChart a V = onChart b V
  suffices onChart a ((R.chart X V).reindex.obj I) = onChart b ((R.chart X V).reindex.obj I) by
    rwa [hi] at this
  rw [← onChart_eq_iff]
  apply ((atChart R V).obj N).property.hom_ext_ofArrows _ hf
  intro i
  rw [← NatTrans.naturality, ← NatTrans.naturality, ha]

private def freeAt (V : EtaleChart X) : Modules X :=
  (PresheafOfModules.sheafification.{u} (R := structureRing X) (𝟙 (structureRing X).obj)).obj
    ((PresheafOfModules.free (structureRing X).obj).obj (yoneda.obj V))

private theorem onChart_ext (V : EtaleChart X) {M N : Modules X} (a b : M ⟶ N)
    (h : ∀ f : freeAt V ⟶ M, f ≫ a = f ≫ b) : onChart a V = onChart b V := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (R := structureRing X)
    (𝟙 (structureRing X).obj)
  let G := (PresheafOfModules.free (structureRing X).obj).obj (yoneda.obj V)
  ext x
  let F := SheafOfModules.forget.{u} (structureRing X) ⋙ PresheafOfModules.restrictScalars
    (𝟙 (structureRing X).obj)
  obtain ⟨g, rfl⟩ := (PresheafOfModules.freeYonedaEquiv (M := F.obj M) (X := V)).surjective x
  obtain ⟨f, rfl⟩ := (adj.homEquiv G M).surjective g
  have he := congrArg (adj.homEquiv G N) (h f)
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right] at he
  exact congrArg PresheafOfModules.freeYonedaEquiv he

omit [SourceTheory] in
private theorem separatorAux {A : Type*} [Category* A] [HasZeroMorphisms A]
    [HasColimitsOfSize.{u, u} A] {ι : Type u} (G : ι → A)
    (h : (ObjectProperty.ofObj G).IsSeparating) : HasSeparator A :=
  ⟨_, h.isSeparator_coproduct⟩

omit [SourceTheory] in
private theorem smallExt {A : Type*} [Category* A] [EssentiallySmall.{u} A]
    {P Q : Aᵒᵖ ⥤ AddCommGrpCat.{u}} (a b : P ⟶ Q)
    (h : ∀ i, a.app (op ((equivSmallModel.{u} A).inverse.obj i)) =
      b.app (op ((equivSmallModel.{u} A).inverse.obj i))) : a = b := by
  let e := equivSmallModel.{u} A
  apply NatTrans.ext
  funext Z
  obtain ⟨Z⟩ := Z
  rw [← cancel_mono (Q.map (e.unitIso.inv.app Z).op), ← a.naturality, ← b.naturality]
  exact congrArg (fun f => P.map (e.unitIso.inv.app Z).op ≫ f) (h (e.functor.obj Z))

private theorem hasSeparator (U : EtaleChart X) :
    (atChart R U).Faithful → HasSeparator (Modules X) := by
  intro hfaith
  let A := Scheme.AffineEtale.Spec U.scheme
  let e := equivSmallModel.{u} U.scheme.AffineEtale
  let F := A.sheafPushforwardContinuous AddCommGrpCat.{u}
    (Scheme.AffineEtale.topology U.scheme) U.scheme.smallEtaleTopology
  let G (i : SmallModel.{u} U.scheme.AffineEtale) :=
    freeAt ((R.chart X U).reindex.obj (A.obj (e.inverse.obj i)))
  apply separatorAux G
  intro M N a b h
  apply (atChart R U).map_injective
  apply F.map_injective
  apply Sheaf.hom_ext
  apply smallExt.{u}
  intro i
  exact onChart_ext ((R.chart X U).reindex.obj (A.obj (e.inverse.obj i))) a b (h _ ⟨i⟩)

private theorem ab5 : AB5OfSize.{u, u} (Modules X) := by
  constructor
  intro K _ _
  let T := (structureRing X).obj
  have : HasExactColimitsOfShape K (PresheafOfModules.{u} T) := by
    exact HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf.{u} T)
  exact (PresheafOfModules.sheafificationAdjunction (R := structureRing X)
    (𝟙 T)).hasExactColimitsOfShape K

/-- For a chart site with native restrictions, a representably étale chart epimorphic as a
map of fppf sheaves gives a faithful module restriction and a Grothendieck abelian category
of module sheaves relative to the universe of the section groups. -/
public theorem grothendieckOfEpiChart (U : EtaleChart X) [Epi U.map] :
    (chartModuleRestriction (R.chart X U)).Faithful ∧ IsGrothendieckAbelian.{u} (Modules X) := by
  have hf := restrict_faithful R U
  have hs : IsGrothendieckAbelian.{u} (Sheaf U.scheme.smallEtaleTopology AddCommGrpCat.{u}) :=
    inferInstance
  have := hs.locallySmall
  exact ⟨Functor.Faithful.of_comp _ (SheafOfModules.toSheaf (etaleStructureRing O U.scheme)),
    ⟨locallySmall_of_faithful (atChart R U), inferInstance, ab5, hasSeparator R U hf⟩⟩

include R in
/-- Given a source theory and a chart restriction system, the base change of a proper, flat,
locally finitely presented family of algebraic spaces to an affine scheme has an epimorphic
étale chart whose underlying scheme is literally the spectrum of its chosen ring. -/
public theorem exists_epi_affineSourceChart (D : ProperSpaceSituation.{u})
    (T : AffineProperFamily D) :
    ∃ B : AffineSourceChart (familySpace D T.test), Epi B.chart.map := by
  have : IsAffine T.test.scheme := by rw [T.scheme_eq]; infer_instance
  obtain ⟨U, _, _⟩ := D.quasiCompact T.test.scheme T.test.map
  exact reindex_epi R U

end MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
