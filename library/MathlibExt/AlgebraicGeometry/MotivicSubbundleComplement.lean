/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Restricting a subbundle map to the complement of zero

Locally lift a finite frame of the cokernel through the quotient map. The resulting
splitting survives pullback to a field-valued point. Thus if the image of such a point
is on the zero section, its classifying section was already zero. This detects the
range inclusion needed for the lift through the target open immersion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries CurveVectorBundles GenericSectionMaps GeneralModuleTotalSpaces
open FiniteTransferCycleModels NisnevichTransferModels MotivicBundleModels
open GeneralMotivicBundleFrameMaps

section LocalSplitting

open Scheme.Modules
open CategoryTheory.Functor

local notation "pull" => Scheme.Modules.pullback

variable {X : Scheme.{0}} {M N : X.Modules}

-- Choose one neighbourhood for the whole frame, including the empty frame in rank zero.
private lemma lift_frame (p : M ⟶ N) [Epi p] {q : ℕ} (s : Fin q → Γ(N, ⊤)) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ i, N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (s i) ∈
      Set.range (p.app V) := by
  choose U hU hx t ht using fun i ↦ (Hom.epi_iff_locallySurjective p).mp inferInstance
    ⊤ (s i) x (by simp)
  let V : X.Opens := ⟨⋂ i, (U i : Set X), isOpen_iInter_of_finite fun i ↦ (U i).isOpen⟩
  refine ⟨V, Set.mem_iInter.mpr hx, fun i ↦ ?_⟩
  let j := homOfLE (show V ≤ U i from Set.iInter_subset _ i)
  refine ⟨M.presheaf.map j.op (t i), ?_⟩
  have h := ConcreteCategory.congr_hom (p.mapPresheaf.naturality j.op) (t i)
  change p.app V _ = N.presheaf.map j.op (p.app (U i) (t i)) at h
  refine h.trans ?_
  rw [ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma split_restrict (p : M ⟶ N) [Epi p] {q : ℕ} (e : N ≅ trivialBundle X q)
    (x : X) : ∃ V : X.Opens, x ∈ V ∧ IsSplitEpi ((restrictFunctor V.ι).map p) := by
  let b (i : Fin q) : structureModule X ⟶ N := Sigma.ι (fun _ : Fin q ↦ structureModule X) i ≫ e.inv
  let s (i : Fin q) := homSection (Over.mk X.toSpecΓ) (b i)
  obtain ⟨V, hx, hV⟩ := lift_frame p s x
  let F := restrictFunctor V.ι
  let G := pushforward V.ι
  let adj := restrictAdjunction V.ι
  have h (i : Fin q) : (adj.unit.app N).app ⊤ (s i) ∈ Set.range ((G.map (F.map p)).app ⊤) := by
    change N.presheaf.map (homOfLE (le_top : V.ι ''ᵁ ⊤ ≤ ⊤)).op (s i) ∈
      Set.range (p.app (V.ι ''ᵁ ⊤))
    rw [V.ι_image_top]
    exact hV i
  choose t ht using h
  let l (i : Fin q) := topSectionHom X (G.obj (F.obj M)) (t i)
  have hl (i : Fin q) : l i ≫ G.map (F.map p) = b i ≫ adj.unit.app N := by
    apply (Function.LeftInverse.injective (sectionHom_homSection (Over.mk X.toSpecΓ) _))
    change (G.map (F.map p)).app ⊤ (homSection (Over.mk X.toSpecΓ) (l i)) = _
    rw [show homSection (Over.mk X.toSpecΓ) (l i) = t i from homSection_sectionHom _ _ _]
    exact ht i
  refine ⟨V, hx, ⟨⟨⟨(adj.homEquiv _ _).symm (e.hom ≫ Sigma.desc l), ?_⟩⟩⟩⟩
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, e.inv_hom_id_assoc]
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc]
  exact (hl i).trans (Category.assoc ..)

private lemma mono_restrict (a : M ⟶ N) [Mono a] (V : X.Opens) :
    Mono ((restrictFunctor V.ι).map a) := by
  apply (toPresheaf _).mono_of_mono_map
  refine (NatTrans.mono_iff_mono_app _).mpr fun U ↦ ?_
  have hm : Mono ((toPresheaf X).map a) := preserves_mono_of_preservesLimit _ _
  exact (NatTrans.mono_iff_mono_app _).mp hm (.op (V.ι ''ᵁ U.unop))

private lemma split_on_chart (a : M ⟶ N) [Mono a] (U : X.Opens) (V : U.toScheme.Opens)
    (hs : IsSplitEpi ((restrictFunctor V.ι).map ((restrictFunctor U.ι).map (cokernel.π a)))) :
    IsSplitMono ((restrictFunctor V.ι).map ((restrictFunctor U.ι).map a)) := by
  let F := restrictFunctor U.ι ⋙ restrictFunctor V.ι
  let S := ShortComplex.mk (F.map a) (F.map (cokernel.π a)) (by simp [← Functor.map_comp])
  have he : S.Exact := S.exact_of_g_is_cokernel (isColimitOfHasCokernelOfPreservesColimit F a)
  have := mono_restrict a U
  obtain ⟨s⟩ := hs.exists_splitEpi
  exact (ShortComplex.Splitting.ofExactOfSection S he s.section_ s.id
    (mono_restrict _ V)).isSplitMono_f

private lemma mono_via_open {T : Scheme.{0}} (a : M ⟶ N) (f : T ⟶ X) (U : X.Opens)
    (g : T ⟶ U) (h : g ≫ U.ι = f)
    (hm : Mono ((pull g).map ((restrictFunctor U.ι).map a))) : Mono ((pull f).map a) := by
  let e := isoWhiskerRight (restrictFunctorIsoPullback U.ι) (pull g) ≪≫
    pullbackComp g U.ι ≪≫ pullbackCongr h
  have : Mono ((restrictFunctor U.ι ⋙ pull g).map a) := hm
  exact mono_of_mono_fac (e.inv.naturality a)

private lemma mono_at_point {T : Scheme.{0}} [Subsingleton T] (t : T) (f : T ⟶ X)
    (a : M ⟶ N) [Mono a] {q : ℕ} (hQ : AlgebraicBundleGeometry.IsBundle (cokernel a) q) :
    Mono ((pull f).map a) := by
  obtain ⟨U, hu, ⟨e⟩⟩ := hQ (f t)
  have hu' : Set.range f ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y t]
  let g := IsOpenImmersion.lift U.ι f hu'
  apply mono_via_open a f U g (IsOpenImmersion.lift_fac ..)
  obtain ⟨V, hv, hs⟩ := split_restrict ((restrictFunctor U.ι).map (cokernel.π a))
    ((restrictFunctorIsoPullback U.ι).app _ ≪≫ e) (g t)
  have hv' : Set.range g ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y t]
  apply mono_via_open _ g V _ (IsOpenImmersion.lift_fac V.ι g hv')
  have := split_on_chart a U V hs
  infer_instance

end LocalSplitting

section TotalSpaces

open Scheme.Modules

variable {X T Z : Scheme.{0}} {M : X.Modules} (V : TotalSpace X M)

private abbrev taut := topSectionHom V.total _ V.universalSection

-- Vanishing is independent of the isomorphisms comparing two successive pullbacks.
private lemma zero_on_comp (f : T ⟶ Z) (g : Z ⟶ X) {N : X.Modules} (u : M ⟶ N) :
    (Scheme.Modules.pullback (f ≫ g)).map u = 0 ↔
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map u) = 0 := by
  let e := pullbackComp f g
  rw [← comp_eq_zero_iff_of_epi (e.hom.app M), ← e.hom.naturality u,
    comp_eq_zero_iff_of_mono]
  rfl

private lemma taut_lift (f : Z ⟶ X) (s : Γ((Scheme.Modules.pullback f).obj M, ⊤))
    (F : Z.Modules ⥤ T.Modules) :
    F.map (topSectionHom Z _ s) = 0 ↔
      F.map ((Scheme.Modules.pullback (V.lift f s)).map (taut V)) = 0 := by
  let g := V.lift f s
  let e := pullbackComp g V.projection ≪≫ pullbackCongr (V.lift_over f s)
  have h : topSectionHom Z _ s = LineBundleTaskContracts.pullbackSection g (taut V) ≫
      e.hom.app M := by
    refine (congrArg (topSectionHom Z _) (V.lift_section f s).symm).trans ?_
    exact sectionHom_homSection (Over.mk Z.toSpecΓ) _ _
  rw [h, LineBundleTaskContracts.pullbackSection, Functor.map_comp, comp_eq_zero_iff_of_mono,
    Functor.map_comp, comp_eq_zero_iff_of_epi]

private lemma taut_zero (b : T ⟶ X) :
    (Scheme.Modules.pullback (b ≫ V.zero)).map (taut V) = 0 := by
  rw [zero_on_comp]
  apply (taut_lift V (𝟙 X) 0 (Scheme.Modules.pullback b)).mp
  rw [show topSectionHom X ((Scheme.Modules.pullback (𝟙 X)).obj M) 0 = 0 from
    sectionHom_homSection (Over.mk X.toSpecΓ) _ 0, Functor.map_zero]

private lemma factor_zero (g : T ⟶ V.total)
    (hg : (Scheme.Modules.pullback g).map (taut V) = 0) :
    g = (g ≫ V.projection) ≫ V.zero := by
  let p := g ≫ V.projection
  have h (u : T ⟶ V.total) (hu : u ≫ V.projection = p)
      (hz : (Scheme.Modules.pullback u).map (taut V) = 0) : u = V.lift p 0 := by
    apply V.lift_unique _ _ _ hu
    unfold taut at hz
    simp only [pulledSection, LineBundleTaskContracts.pullbackSection, hz, comp_zero, zero_comp]
    rfl
  exact (h g rfl hg).trans (h (p ≫ V.zero) (by simp) (taut_zero V p)).symm

end TotalSpaces

section Geometry

variable {k : Type} [Field k] {X : SmoothScheme k} {M N : X.scheme.left.Modules}
  {d e q : ℕ} (G : BundleGeometry X M d) (H : BundleGeometry X N e)
  (a : M ⟶ (Scheme.Modules.pullback (𝟙 X.scheme.left)).obj N) [Mono a]
  (hQ : AlgebraicBundleGeometry.IsBundle (cokernel a) q)

include hQ in
private lemma reflect_zero {T : Scheme.{0}} [Subsingleton T] (t : T)
    (g : T ⟶ G.total.total) (b : T ⟶ X.scheme.left)
    (h : g ≫ moduleTotalMap G H (𝟙 X) a = b ≫ H.total.zero) :
    g = (g ≫ G.total.projection) ≫ G.total.zero := by
  let p := G.total.projection
  let F := Scheme.Modules.pullback g
  let P := Scheme.Modules.pullback p
  let c := (Scheme.Modules.pullbackComp p (𝟙 X.scheme.left)).hom.app N
  let s := (P.map a ≫ c).app ⊤ G.total.universalSection
  have ht : (Scheme.Modules.pullback (g ≫ moduleTotalMap G H (𝟙 X) a)).map (taut H.total) = 0 := by
    rw [h]
    exact taut_zero H.total b
  rw [zero_on_comp] at ht
  have hs := (taut_lift H.total (p ≫ 𝟙 _) s F).mpr ht
  have he : topSectionHom _ _ s = taut G.total ≫ P.map a ≫ c := by
    rw [← sectionHom_homSection (Over.mk G.total.total.toSpecΓ) _ (taut G.total ≫ P.map a ≫ c)]
    apply congrArg (topSectionHom G.total.total _)
    exact congrArg ((P.map a ≫ c).app ⊤) (homSection_sectionHom
      (Over.mk G.total.total.toSpecΓ) _ G.total.universalSection).symm
  have : Mono (F.map (P.map a)) := by
    let i := Scheme.Modules.pullbackComp g p
    have := mono_at_point t (g ≫ p) a hQ
    exact mono_of_mono_fac (i.hom.naturality a)
  apply factor_zero
  rwa [he, Functor.map_comp, Functor.map_comp, comp_eq_zero_iff_of_mono] at hs

-- A point over the target zero section gives a field-valued point of the fibre product.
include hQ in
private lemma subbundle_range :
    Set.range (G.complementInclusion.left ≫ (moduleSmoothMap G H (𝟙 X) a).left) ⊆
      Set.range H.complementInclusion.left := by
  rw [H.complement_eq]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  let m := G.complementInclusion.left ≫ (moduleSmoothMap G H (𝟙 X) a).left
  let z := H.total.zero ≫ H.totalIso.inv
  obtain ⟨w, _, _⟩ := (Scheme.Pullback.Triplet.mk' (f := m) (g := z) x y hy.symm).exists_preimage
  let r := (pullback m z).fromSpecResidueField w
  let u := r ≫ pullback.fst m z
  let b := r ≫ pullback.snd m z
  let g := u ≫ G.complementInclusion.left ≫ G.totalIso.hom
  have h : g ≫ moduleTotalMap G H (𝟙 X) a = b ≫ H.total.zero := by
    apply (cancel_mono H.totalIso.inv).mp
    have hc : u ≫ m = b ≫ z := by rw [Category.assoc, pullback.condition, ← Category.assoc]
    simpa only [g, m, z, moduleSmoothMap, Over.homMk_left, Category.assoc] using hc
  let t : Spec ((pullback m z).residueField w) := default
  have hz := reflect_zero G H a hQ t g b h
  have hu : u ≫ G.complementInclusion.left = (g ≫ G.total.projection) ≫
      G.total.zero ≫ G.totalIso.inv := by
    rw [← Category.assoc, ← hz]
    simp [g]
  have hn : G.complementInclusion.left (u t) ∈ Set.range G.complementInclusion.left :=
    Set.mem_range_self _
  rw [G.complement_eq] at hn
  exact hn ⟨(g ≫ G.total.projection) t, congrArg (fun f ↦ f t) hu.symm⟩

end Geometry

/-- A locally free cokernel makes the original monomorphism fibrewise injective. -/
public def native_subbundle_complement (k : Type) [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    (X : SmoothScheme k) (M N : X.scheme.left.Modules) (d e q : ℕ)
    (G : BundleGeometry X M d) (H : BundleGeometry X N e)
    (a : M ⟶ (Scheme.Modules.pullback (𝟙 X.scheme.left)).obj N) [Mono a]
    (hQ : AlgebraicBundleGeometry.IsBundle (cokernel a) q) :
    ComplementMap G H (𝟙 X) a := by
  let m := G.complementInclusion ≫ moduleSmoothMap G H (𝟙 X) a
  let j := H.complementInclusion
  have h := IsOpenImmersion.lift_fac j.left m.left (subbundle_range G H a hQ)
  refine ⟨Over.homMk (IsOpenImmersion.lift j.left m.left _) ?_, Over.OverMorphism.ext h.symm⟩
  rw [← Over.w j, ← Category.assoc, h, Over.w]

end WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom
