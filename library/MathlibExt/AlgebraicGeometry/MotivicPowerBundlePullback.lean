/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerDescentModels
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Pullback of the associated power bundle

The universal vector on the original total space pulls back to the fiber product.
The comparison for composite inverse images identifies sections on each test scheme,
so this fiber product represents sections of the pulled-back module.

Sources: Voevodsky, *Reduced power operations in motivic cohomology*, Construction 5.3;
Stacks Project, Tag 01M1 (vector bundles).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry TopologicalSpace
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicFinitePermutationModels MotivicPowerQuotientModels MotivicPowerDescentModels
open GeneralModuleTotalSpaces MotivicBundleModels GeneralMotivicBundleFrameMaps

private abbrev imageSection {S : Scheme.{0}} {M N : S.Modules} (u : M ⟶ N)
    (s : Γ(M, ⊤)) : Γ(N, ⊤) := u.app ⊤ s

private abbrev baseSection {S T : Scheme.{0}} (f : T ⟶ S) (M : S.Modules) (s : Γ(M, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M |>.app ⊤ <| s

private lemma image_comp {S : Scheme.{0}} {M N K : S.Modules} (a : M ⟶ N) (b : N ⟶ K)
    (s : Γ(M, ⊤)) : imageSection (a ≫ b) s = imageSection b (imageSection a s) := rfl

private lemma base_naturality {S T : Scheme.{0}} (f : T ⟶ S) {M N : S.Modules}
    (u : M ⟶ N) (s : Γ(M, ⊤)) :
    baseSection f N (imageSection u s) =
      imageSection ((Scheme.Modules.pullback f).map u) (baseSection f M s) :=
  congrArg (fun a => imageSection a s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality u)

private lemma base_comp {S T Z : Scheme.{0}} (a : T ⟶ S) (b : S ⟶ Z) (M : Z.Modules)
    (s : Γ(M, ⊤)) :
    baseSection a _ (baseSection b M s) =
      imageSection ((Scheme.Modules.pullbackComp a b).inv.app M) (baseSection (a ≫ b) M s) := by
  have e := unit_conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
    (Scheme.Modules.pullbackPushforwardAdjunction a))
    (Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b)) (Scheme.Modules.pullbackComp a b).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at e
  exact congrArg (fun m => imageSection m s) e

private lemma base_eq_pull {S T : Scheme.{0}} (a : T ⟶ S) (M : S.Modules) (s : Γ(M, ⊤)) :
    imageSection (LineBundleTaskContracts.pullbackSection a
      (GenericSectionMaps.topSectionHom S M s)) (1 : Γ(T, ⊤)) = baseSection a M s := by
  let u := AlgebraicBundleGeometry.pullbackUnit T S a
  let t := GenericSectionMaps.topSectionHom S M s
  let adj := Scheme.Modules.pullbackPushforwardAdjunction a
  have hu : adj.unit.app (CoherentCurveLinearSeries.structureModule S) ≫
      (Scheme.Modules.pushforward a).map u.hom =
      SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  let os : Γ(CoherentCurveLinearSeries.structureModule S, ⊤) := (1 : Γ(S, ⊤))
  let ot : Γ(CoherentCurveLinearSeries.structureModule T, ⊤) := (1 : Γ(T, ⊤))
  have hone := congrArg (fun (m : CoherentCurveLinearSeries.structureModule S ⟶ _) =>
    imageSection m os) hu
  have h1 : imageSection u.hom (baseSection a _ os) = ot := hone.trans a.appTop.hom.map_one
  have h2 : imageSection u.inv ot = baseSection a _ os := by
    rw [← h1, ← image_comp, u.hom_inv_id]
    rfl
  have ht : imageSection t os = s :=
    GenericSectionMaps.homSection_sectionHom (Over.mk S.toSpecΓ) M s
  change imageSection ((Scheme.Modules.pullback a).map t) (imageSection u.inv ot) = _
  rw [h2, ← base_naturality, ht]

private lemma pull_eq {S T Z : Scheme.{0}} (M : S.Modules) (p : Z ⟶ S)
    (s : Γ((Scheme.Modules.pullback p).obj M, ⊤)) (f : T ⟶ S) (a : T ⟶ Z) (w : a ≫ p = f) :
    pulledSection M p s f a w =
      imageSection ((Scheme.Modules.pullbackCongr w).hom.app M)
        (imageSection ((Scheme.Modules.pullbackComp a p).hom.app M) (baseSection a _ s)) := by
  exact congrArg (fun x => imageSection ((Scheme.Modules.pullbackCongr w).hom.app M)
    (imageSection ((Scheme.Modules.pullbackComp a p).hom.app M) x)) (base_eq_pull a _ s)

private lemma locallyFreePullback {S T : Scheme.{0}} (f : T ⟶ S) {M : S.Modules} {r : ℕ}
    (hM : AlgebraicBundleGeometry.IsBundle M r) :
    AlgebraicBundleGeometry.IsBundle ((Scheme.Modules.pullback f).obj M) r := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hM (f x)
  refine ⟨f ⁻¹ᵁ U, hx, ⟨((Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app M) ≪≫
    ((Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app M) ≪≫
    ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm.app M) ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ ?_⟩⟩
  exact (asIso (sigmaComparison (Scheme.Modules.pullback (f ∣_ U)) _)).symm ≪≫
    Sigma.mapIso (fun _ => AlgebraicBundleGeometry.pullbackUnit _ _ (f ∣_ U))

private abbrev via {S T Z : Scheme.{0}} (M : Z.Modules) (a : T ⟶ S) (b : S ⟶ Z)
    (c : T ⟶ Z) (w : a ≫ b = c) :=
  ((Scheme.Modules.pullbackComp a b) ≪≫ Scheme.Modules.pullbackCongr w).app M

private lemma via_self {S T Z : Scheme.{0}} (M : Z.Modules) (a : T ⟶ S) (b : S ⟶ Z) :
    via M a b (a ≫ b) rfl = (Scheme.Modules.pullbackComp a b).app M := by
  simp [via, Scheme.Modules.pullbackCongr]

private lemma image_hom_inv {S : Scheme.{0}} {M N : S.Modules} (e : M ≅ N) (x : Γ(N, ⊤)) :
    imageSection e.hom (imageSection e.inv x) = x :=
  congrArg (fun m => imageSection m x) e.inv_hom_id

private lemma via_assoc {S T Z B : Scheme.{0}} (M : B.Modules)
    (a : T ⟶ S) (b : S ⟶ Z) (c : Z ⟶ B) {d : T ⟶ Z} {e : S ⟶ B} {t : T ⟶ B}
    (hd : a ≫ b = d) (he : b ≫ c = e) (ht : d ≫ c = t) :
    (via ((Scheme.Modules.pullback c).obj M) a b d hd).hom ≫
        (via M d c t ht).hom =
      (Scheme.Modules.pullback a).map (via M b c e he).hom ≫
        (via M a e t (by rw [← he, ← Category.assoc, hd, ht])).hom := by
  subst d e t
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_associativity a b c) M
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app] at h
  simp only [Category.id_comp, eqToHom_app] at h
  let u := (Scheme.Modules.pullbackComp a (b ≫ c)).app M
  let v := (Scheme.Modules.pullback a).mapIso ((Scheme.Modules.pullbackComp b c).app M)
  let t := (Scheme.Modules.pullbackCongr (Category.assoc a b c).symm).app M
  let ab := (Scheme.Modules.pullbackComp a b).hom.app ((Scheme.Modules.pullback c).obj M)
  let bc := (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app M
  have key : u.inv ≫ v.inv ≫ ab ≫ bc = t.hom := by
    simpa only [u, v, ab, bc, t, Scheme.Modules.pullbackCongr, Iso.app_inv, Iso.app_hom,
      Functor.mapIso_inv, eqToIso.hom, eqToHom_app] using h
  have flat : ab ≫ bc = v.hom ≫ u.hom ≫ t.hom := by
    rw [← key]
    simp only [Iso.hom_inv_id_assoc]
  simpa only [via, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Scheme.Modules.pullbackCongr,
    eqToIso.hom, eqToHom_app, eqToHom_refl, Category.comp_id, u, v, ab, bc, t,
    Functor.mapIso_hom, NatTrans.id_app] using flat

private lemma pull_via {S T Z : Scheme.{0}} (M : S.Modules) (p : Z ⟶ S)
    (s : Γ((Scheme.Modules.pullback p).obj M, ⊤)) (f : T ⟶ S) (a : T ⟶ Z) (w : a ≫ p = f) :
    pulledSection M p s f a w = imageSection (via M a p f w).hom (baseSection a _ s) :=
  pull_eq M p s f a w

section BaseChange

variable {S B D : Scheme.{0}} {M : S.Modules} (V : TotalSpace S M)
  (f : B ⟶ S) (q : D ⟶ V.total) (p : D ⟶ B) (w : q ≫ V.projection = p ≫ f)

private def vectorSection :
    Γ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj M), ⊤) :=
  imageSection (via M p f _ rfl).inv
    (imageSection (via M q V.projection _ w).hom (baseSection q _ V.universalSection))

set_option maxHeartbeats 1000000 in
-- Comparing the two composites elaborates nested inverse images on both sides of the square.
private lemma vectorSection_spec {T : Scheme.{0}} (t : T ⟶ B) (a : T ⟶ D) (ha : a ≫ p = t) :
    imageSection (via M t f _ rfl).hom (pulledSection _ p (vectorSection V f q p w) t a ha) =
      pulledSection M V.projection V.universalSection (t ≫ f) (a ≫ q)
        (by rw [Category.assoc, w, ← Category.assoc, ha]) := by
  have hq : (a ≫ q) ≫ V.projection = t ≫ f := by rw [Category.assoc, w, ← Category.assoc, ha]
  let E := (Scheme.Modules.pullback f).obj M
  let N := (Scheme.Modules.pullback V.projection).obj M
  let s := vectorSection V f q p w
  let cp := via M p f _ rfl
  let cq := via M q V.projection _ w
  let top := via M a (p ≫ f) (t ≫ f) (by rw [← Category.assoc, ha])
  let last := via M (a ≫ q) V.projection (t ≫ f) hq
  let x := baseSection q N V.universalSection
  have cancel : imageSection cp.hom s = imageSection cq.hom x := image_hom_inv cp _
  have paste₁ := via_assoc M a p f ha rfl rfl
  have paste₂ := via_assoc M a q V.projection rfl w hq
  have restore : imageSection (via N a q _ rfl).hom (baseSection a _ x) =
      baseSection (a ≫ q) N V.universalSection := by
    rw [via_self]
    exact (congrArg (imageSection ((Scheme.Modules.pullbackComp a q).app N).hom)
      (base_comp a q N V.universalSection)).trans
      (image_hom_inv ((Scheme.Modules.pullbackComp a q).app N) _)
  calc
    _ = imageSection ((via E a p t ha).hom ≫ (via M t f _ rfl).hom) (baseSection a _ s) := by
      rw [pull_via]; rfl
    _ = imageSection ((Scheme.Modules.pullback a).map cp.hom ≫ top.hom) (baseSection a _ s) :=
      congrArg (fun m => imageSection m (baseSection a _ s)) paste₁
    _ = imageSection top.hom (baseSection a _ (imageSection cp.hom s)) :=
      congrArg (imageSection top.hom) (base_naturality a cp.hom s).symm
    _ = imageSection top.hom (baseSection a _ (imageSection cq.hom x)) :=
      congrArg (fun z => imageSection top.hom (baseSection a _ z)) cancel
    _ = imageSection ((Scheme.Modules.pullback a).map cq.hom ≫ top.hom) (baseSection a _ x) :=
      congrArg (imageSection top.hom) (base_naturality a cq.hom x)
    _ = imageSection ((via N a q _ rfl).hom ≫ last.hom) (baseSection a _ x) :=
      congrArg (fun m => imageSection m (baseSection a _ x)) paste₂.symm
    _ = imageSection last.hom (baseSection (a ≫ q) N V.universalSection) :=
      congrArg (imageSection last.hom) restore
    _ = _ := (pull_via M V.projection V.universalSection _ _ hq).symm

private def changedTotal (square : IsPullback q p V.projection f) :
    TotalSpace B ((Scheme.Modules.pullback f).obj M) where
  total := D
  projection := p
  universalSection := vectorSection V f q p square.w
  universal T t s := by
    let s' := imageSection (via M t f _ rfl).hom s
    let v := V.lift (t ≫ f) s'
    let g := square.lift v t (V.lift_over _ _)
    have hg : g ≫ p = t := square.lift_snd _ _ _
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · have hv := vectorSection_spec V f q p square.w t g hg
      have hq : g ≫ q = v := square.lift_fst _ _ _
      simp only [hq] at hv
      rw [V.lift_section] at hv
      exact (ConcreteCategory.bijective_of_isIso ((via M t f _ rfl).hom.app ⊤)).injective hv
    · rintro g' ⟨hp, hs⟩
      apply square.hom_ext _ (hp.trans hg.symm)
      rw [show g ≫ q = v from square.lift_fst _ _ _]
      apply V.lift_unique _ _ _ (by rw [Category.assoc, square.w, ← Category.assoc, hp])
      rw [← vectorSection_spec V f q p square.w t g' hp, hs]

end BaseChange

section Geometry

variable {k : Type} [Field k]

/-- Let $X$ and $Y$ be smooth separated schemes of finite type over a field $k$.
In any chosen smooth product system, the two projections from $X \times_k Y$ form a
pullback square of schemes with the structure maps to $\operatorname{Spec} k$. -/
public lemma productSquare (P : SmoothProductSystem k) (X Y : SmoothScheme k) :
    IsPullback (P.geometry X Y).snd.left (P.geometry X Y).fst.left Y.scheme.hom X.scheme.hom := by
  apply IsPullback.flip
  exact IsPullback.of_iso_pullback ⟨(Over.w _).trans (Over.w _).symm⟩
    (P.geometry X Y).iso rfl rfl

/-- Let $X$, $Y$ and $Z$ be smooth separated schemes of finite type over a field $k$,
and let $g : Y \to Z$ be a $k$-morphism. In any chosen smooth product system, the square
of schemes with sides $g$, $\mathrm{id}_X \times g : X \times_k Y \to X \times_k Z$
and the two second projections is a pullback. -/
public lemma productMapSquare (P : SmoothProductSystem k) (X : SmoothScheme k)
    {Y Z : SmoothScheme k} (g : Y ⟶ Z) :
    IsPullback (P.geometry X Y).snd.left (((P.tensor.obj X).map g).left)
      g.left (P.geometry X Z).snd.left := by
  have hs : ((P.tensor.obj X).map g).left ≫ (P.geometry X Z).snd.left =
      (P.geometry X Y).snd.left ≫ g.left := by
    have h : (P.tensor.obj X).map g ≫ (P.geometry X Z).snd = (P.geometry X Y).snd ≫ g := by
      simpa using P.map_snd X X Y Z (𝟙 X) g
    exact congrArg Over.Hom.left h
  have hf : ((P.tensor.obj X).map g).left ≫ (P.geometry X Z).fst.left =
      (P.geometry X Y).fst.left := by
    have h : (P.tensor.obj X).map g ≫ (P.geometry X Z).fst = (P.geometry X Y).fst := by
      simpa using P.map_fst X X Y Z (𝟙 X) g
    exact congrArg Over.Hom.left h
  apply IsPullback.of_bot _ hs.symm (productSquare P X Z)
  rw [hf, Over.w]
  exact productSquare P X Y

private def openSmooth (Y : SmoothScheme k) (O : Y.scheme.left.Opens) : SmoothScheme k := by
  letI : NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  letI : IsNoetherian O.toScheme :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := NoetherianSpace.compactSpace _ }
  exact { scheme := Over.mk (O.ι ≫ Y.scheme.hom)
          finiteType := inferInstanceAs (LocallyOfFiniteType (O.ι ≫ Y.scheme.hom))
          quasiCompact := inferInstanceAs (QuasiCompact (O.ι ≫ Y.scheme.hom))
          noetherian := inferInstanceAs (IsNoetherian O.toScheme)
          smooth := inferInstanceAs (Smooth (O.ι ≫ Y.scheme.hom))
          separated := inferInstanceAs (IsSeparated (O.ι ≫ Y.scheme.hom)) }

private def geometryOfTotal {B Y : SmoothScheme k} {M : B.scheme.left.Modules} {r : ℕ}
    (V : TotalSpace B.scheme.left M) (e : Y.scheme.left ≅ V.total)
    (hp : Y.scheme.hom = e.hom ≫ V.projection ≫ B.scheme.hom)
    (hM : AlgebraicBundleGeometry.IsBundle M r) : BundleGeometry B M r := by
  letI : IsSeparated (V.projection ≫ B.scheme.hom) := by
    have hh : V.projection ≫ B.scheme.hom = e.inv ≫ Y.scheme.hom := by simp [hp]
    rw [hh]
    infer_instance
  letI : IsSeparated V.projection := IsSeparated.of_comp V.projection B.scheme.hom
  letI : IsClosedImmersion (V.zero ≫ V.projection) := by rw [V.zero_projection]; infer_instance
  letI : IsClosedImmersion V.zero := IsClosedImmersion.of_comp V.zero V.projection
  let O : Y.scheme.left.Opens :=
    ⟨(Set.range (V.zero ≫ e.inv))ᶜ, (V.zero ≫ e.inv).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  exact { locallyFree := hM, total := V, smoothTotal := Y, totalIso := e, base_eq := hp,
          complement := openSmooth Y O, complementInclusion := Over.homMk O.ι rfl,
          openComplement := inferInstanceAs (IsOpenImmersion O.ι), complement_eq := O.range_ι }

set_option maxHeartbeats 800000 in
-- Identifying the representing map unfolds the smooth presentation and its inverse-image functors.
private def productBundle (P : SmoothProductSystem k) (X : SmoothScheme k)
    {Y : SmoothScheme k} {M : Y.scheme.left.Modules} {r : ℕ} (G : BundleGeometry Y M r) :
    {H : BundleGeometry (P.obj X Y) ((Scheme.Modules.pullback (P.geometry X Y).snd.left).obj M) r //
      IsPullback (moduleSmoothMap H G (P.geometry X Y).snd (𝟙 _)).left
        H.projection.left G.projection.left (P.geometry X Y).snd.left} := by
  let f := (P.geometry X Y).snd
  let Z := P.obj X G.smoothTotal
  let p := (P.tensor.obj X).map G.projection
  let q := (P.geometry X G.smoothTotal).snd
  let q' := q.left ≫ G.totalIso.hom
  have sq : IsPullback q.left p.left G.projection.left f.left := productMapSquare P X G.projection
  have sq' : IsPullback q' p.left G.total.projection f.left := by
    exact sq.of_iso (Iso.refl _) G.totalIso (Iso.refl _) (Iso.refl _) (by simp [q'])
      (by simp) (by simp [BundleGeometry.projection]) (by simp)
  let T := changedTotal G.total f.left q' p.left sq'
  let H := geometryOfTotal (Y := Z) T (Iso.refl _)
    (by change Z.scheme.hom = 𝟙 _ ≫ p.left ≫ (P.obj X Y).scheme.hom
        rw [Category.id_comp]; exact (Over.w p).symm) (locallyFreePullback f.left G.locallyFree)
  have hq : moduleTotalMap H G f (𝟙 _) = q' := by
    symm
    apply G.total.lift_unique _ _ _ sq'.w
    change pulledSection M G.total.projection G.total.universalSection _ q' sq'.w =
      imageSection (((Scheme.Modules.pullback p.left).map (𝟙 _)) ≫
        (Scheme.Modules.pullbackComp p.left f.left).hom.app M)
          (vectorSection G.total f.left q' p.left sq'.w)
    rw [(Scheme.Modules.pullback p.left).map_id, Category.id_comp, pull_via]
    unfold vectorSection
    rw [via_self]
    exact (image_hom_inv ((Scheme.Modules.pullbackComp p.left f.left).app M) _).symm
  have hmap : (moduleSmoothMap H G f (𝟙 _)).left = q.left := by
    change 𝟙 _ ≫ moduleTotalMap H G f (𝟙 _) ≫ G.totalIso.inv = _
    simp [hq, q']
  have hproj : H.projection.left = p.left := Category.id_comp _
  exact ⟨H, by rw [hmap, hproj]; exact sq⟩

end Geometry

section Coordinates

variable {k H : Type} [Field k] [Group H] [Fintype H]
  [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
  (U : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))
  (X : SmoothScheme k) (A : StandardSchemes P) (i : ℕ) (V : VectorQuotient P U r A i)

-- Read a point's vector on the original torsor, using its actual total-space arrow.
private def readVector (T : Over (Spec (.of k)))
    (v : T ⟶ (powerTotal P U (n := n) (A.affine i)).scheme)
    (y : T.left ⟶ V.bundle.smoothTotal.scheme.left) (hy : y = (v ≫ V.map P U r).left) :
    Γ((Scheme.Modules.pullback (v ≫ totalU P U (n := n) (A.affine i) ≫ U.projection).left).obj
      V.module.module, ⊤) :=
  pulledSection _ V.bundle.total.projection V.bundle.total.universalSection _
    (y ≫ V.bundle.totalIso.hom) (by
      subst y
      have h := congrArg Over.Hom.left (V.map_over P U r)
      change (V.map P U r).left ≫ (V.bundle.totalIso.hom ≫ V.bundle.total.projection) =
        (totalU P U (n := n) (A.affine i)).left ≫ U.projection.left at h
      change ((v.left ≫ (V.map P U r).left) ≫ V.bundle.totalIso.hom) ≫ _ = v.left ≫
        ((totalU P U (n := n) (A.affine i)).left ≫ U.projection.left)
      simpa only [Category.assoc] using congrArg (fun a => v.left ≫ a) h)

-- The Cartesian lift preserves all the prescribed coordinates, including over nonreduced tests.
private def normalizedBundle (hV : V.IsNormalized P U r) :
    {W : PullbackPowerBundle P U r A i V (X := X) //
      ∀ (T : Over (Spec (.of k))) (v : T ⟶ (powerTotal P U (n := n) (A.affine i)).scheme)
        (b : T.left ⟶ (P.obj X U.base).scheme.left),
        (v ≫ V.map P U r).left ≫ V.bundle.projection.left = b ≫ (P.geometry X U.base).snd.left →
        ∃ t : T.left ⟶ W.bundle.smoothTotal.scheme.left, t ≫ W.bundle.projection.left = b ∧
          ∃ ht : t ≫ (W.map P U r A i V).left = (v ≫ V.map P U r).left, ∀ j,
            V.module.toPermutationFrame.coordinate T (v ≫ totalU P U (n := n) (A.affine i)) j
                (readVector P U r A i V T v _ ht) =
              powerAffineCoordinate P A i T (v ≫ (P.geometry _ U.total).fst) j} := by
  let B := productBundle P X V.bundle
  let W : PullbackPowerBundle P U r A i V (X := X) := ⟨B.val, B.property⟩
  refine ⟨W, fun T v b h => ?_⟩
  let c := W.cartesian
  refine ⟨c.lift _ b h, c.lift_snd _ b h, c.lift_fst _ b h, ?_⟩
  have read (y : T.left ⟶ V.bundle.smoothTotal.scheme.left) (hy : y = (v ≫ V.map P U r).left) :
      readVector P U r A i V T v y hy = V.section P U r T v := by subst y; rfl
  intro j
  rw [read]
  exact hV T v j

end Coordinates

/-- Construct the native associated bundle pulled to the original X times U/G base. -/
public def powerBundlePullback (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (X : SmoothScheme k) (A : StandardSchemes P) (i : ℕ)
    (V : VectorQuotient P U r A i) (hV : V.IsNormalized P U r) :
    PullbackPowerBundle P U r A i V (X := X) :=
  (normalizedBundle P U r X A i V hV).val

end WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted
