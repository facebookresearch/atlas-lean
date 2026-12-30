/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
import MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Cartesian étale charts for a change of family test

For changes of test the preimage of a chart is represented by an ordinary scheme
pullback. Restricting compatible maps to these squares gives the direct image adjunction.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry AlgebraicSpaceComplexSourceSites ProperSpaceComplexFamilies
open ClassicalComplexesSourceModels SpaceComplexAffinePresentations

noncomputable section
universe u
namespace MathlibExt.AlgebraicGeometry.SpaceFamily

set_option backward.isDefEq.respectTransparency false

variable {D : ProperSpaceSituation.{u}} {T T' T'' : FamilyTest D}
  {X Y : SourceSpace.{u}} {f : X ⟶ Y}

private theorem projectionSquare (T : FamilyTest D) :
    IsPullback (familyProjection D T) (familySourceProjection D T) T.map (sheafMap D.f) := by
  apply IsPullback.flip
  exact IsPullback.of_iso_pullback ⟨by
    simp only [familyProjection, familySourceProjection, Category.assoc, pullback.condition]⟩
    (D.family T.scheme T.map).identification rfl rfl

/-- The projections and the family map form a pullback of sheaves for every change of test. -/
public theorem familySquare (h : T ⟶ T') :
    IsPullback (familyProjection D T) (sheafMap (familyMap h)) (represented.map h.schemeMap)
      (familyProjection D T') := by
  apply IsPullback.of_bot _ (ProperGeometricCoefficientFamilies.familyMap_projection D h).symm
    (projectionSquare T')
  have w : sheafMap (familyMap h) ≫ familySourceProjection D T' = familySourceProjection D T := by
    simp [familyMap, familySourceProjection, sheafMap]
  rw [w, h.commutes]
  exact projectionSquare T

/-- A continuous choice of pullbacks of all target charts, including their scheme projections. -/
private structure Cartesian (f : X ⟶ Y) where
  base : EtaleChart Y ⥤ EtaleChart X
  proj : base ⋙ chartForget X ⟶ chartForget Y
  square : ∀ V, IsPullback (represented.map (proj.app V)) (base.obj V).map V.map (sheafMap f)
  continuous : base.IsContinuous (smallEtaleTopology Y) (smallEtaleTopology X)

/-- Use the limit-preservation instance for `GrothendieckTopology.uliftYoneda` on
the fppf site, with the universe lift used by `represented`. -/
private instance instPreservesPullbacksRepresented :
    PreservesLimitsOfShape WalkingCospan represented.{u} :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (GrothendieckTopology.uliftYoneda.{u + 1} Scheme.fppfTopology.{u}))

private theorem chart_ext {U V : EtaleChart X} {i j : U ⟶ V}
    (h : i.schemeMap = j.schemeMap) : i = j := by
  change ChartHom U V at i j
  cases i
  cases j
  congr

private theorem model_square {F : FppfSheaf.{u}} {A B : Scheme.{u}}
    {a : represented.obj A ⟶ F} {b : represented.obj B ⟶ F} (S : SchemeFibreModel a b) :
    IsPullback (represented.map S.fst) (represented.map S.snd) a b := by
  have := S.comparison_iso
  exact IsPullback.of_iso_pullback ⟨S.commutes⟩ (asIso S.comparison)
    (pullback.lift_fst ..) (pullback.lift_snd ..)

private theorem base_etale (V : EtaleChart Y) {A : Scheme.{u}}
    (p : A ⟶ V.scheme) (a : represented.obj A ⟶ X.sheaf)
    (h : IsPullback (represented.map p) a V.map (sheafMap f)) : IsRepresentablyEtale a := by
  intro B b
  obtain ⟨S, e⟩ := V.etale B (b ≫ sheafMap f)
  have s := model_square S
  let t := h.lift (represented.map S.fst) (represented.map S.snd ≫ b)
    (by rw [Category.assoc]; exact S.commutes)
  let q := represented.preimage t
  have hq : represented.map q = t := represented.map_preimage _
  have w : represented.map q ≫ a = represented.map S.snd ≫ b := by
    rw [hq]; exact h.lift_snd ..
  have k : IsPullback (represented.map q) (represented.map S.snd) a b := by
    apply IsPullback.of_right _ w h
    rw [hq, show t ≫ represented.map p = _ from h.lift_fst ..]
    exact s
  refine ⟨⟨⟨S.scheme, q, S.snd, w⟩, ?_⟩, e⟩
  exact k.isoPullback.isIso_hom

private theorem familyRepresented (h : T ⟶ T') {V : Scheme.{u}}
    (b : represented.obj V ⟶ (familySpace D T').sheaf) :
    ∃ (U : Scheme.{u}) (p : U ⟶ V) (a : represented.obj U ⟶ (familySpace D T).sheaf),
      IsPullback (represented.map p) a b (sheafMap (familyMap h)) ∧
        (Etale h.schemeMap → Etale p) := by
  let v := represented.preimage (b ≫ familyProjection D T')
  have hv : represented.map v = b ≫ familyProjection D T' := represented.map_preimage _
  let p := pullback.fst v h.schemeMap
  let q := pullback.snd v h.schemeMap
  have w : represented.map p ≫ b ≫ familyProjection D T' =
      represented.map q ≫ represented.map h.schemeMap := by
    rw [← hv, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg represented.map pullback.condition
  let a := (familySquare h).lift (represented.map q) (represented.map p ≫ b)
    (by rw [Category.assoc, w])
  refine ⟨_, p, a, ?_, fun _ => by unfold p; infer_instance⟩
  apply IsPullback.of_bot _ (IsPullback.lift_snd ..).symm (familySquare h).flip
  rw [show a ≫ familyProjection D T = _ from (familySquare h).lift_fst .., ← hv]
  exact (IsPullback.of_hasPullback v h.schemeMap).map represented

/-- An ordinary pullback square over the new base represents the preimage of a chart
along a change of test. The resulting chart has the prescribed projection to that base. -/
public theorem from_square (h : T ⟶ T') (V : EtaleChart (familySpace D T'))
    {W : Scheme.{u}} (p : W ⟶ V.scheme) (q : W ⟶ T.scheme)
    (s : IsPullback p q (chartStructuralMap (familyProjection D T') V) h.schemeMap) :
    ∃ a : represented.obj W ⟶ (familySpace D T).sheaf, IsRepresentablyEtale a ∧
      a ≫ familyProjection D T = represented.map q ∧
      a ≫ sheafMap (familyMap h) = represented.map p ≫ V.map := by
  have w : represented.map q ≫ represented.map h.schemeMap =
      (represented.map p ≫ V.map) ≫ familyProjection D T' := by
    rw [← Functor.map_comp, ← s.w, Functor.map_comp, chartStructuralMap_normalized,
      Category.assoc]
  obtain ⟨a, ha, hb⟩ := (familySquare h).exists_lift _ _ w
  refine ⟨a, base_etale (f := familyMap h) V p a ?_, ha, hb⟩
  apply IsPullback.of_bot _ hb.symm (familySquare h).flip
  rw [ha, ← chartStructuralMap_normalized]
  exact s.map represented

private theorem chart_exists (h : T ⟶ T') (V : EtaleChart (familySpace D T')) :
    ∃ (U : EtaleChart (familySpace D T)) (p : U.scheme ⟶ V.scheme),
      IsPullback (represented.map p) U.map V.map (sheafMap (familyMap h)) := by
  obtain ⟨U, p, a, s, _⟩ := familyRepresented h V.map
  exact ⟨⟨U, a, base_etale V p a s⟩, p, s⟩

/-- Along an étale change of test, the composite of a chart with the family map is
representably étale. -/
public theorem chart_forward (h : T ⟶ T') (e : Etale h.schemeMap)
    (U : EtaleChart (familySpace D T)) : IsRepresentablyEtale (U.map ≫ sheafMap (familyMap h)) := by
  intro V b
  obtain ⟨W, p, a, s, hp⟩ := familyRepresented h b
  obtain ⟨A, hA⟩ := U.etale _ a
  have := hp e
  have sq := (model_square A).paste_vert s.flip
  rw [← Functor.map_comp] at sq
  exact ⟨⟨⟨A.scheme, A.fst, A.snd ≫ p, sq.w⟩, sq.isoPullback.isIso_hom⟩, inferInstance⟩

private theorem lift_epi {A B : Scheme.{u}} {F : FppfSheaf.{u}} (a : represented.obj A ⟶ F)
    (b : represented.obj B ⟶ F) [Epi b] (x : A) :
    ∃ (V : Scheme.{u}) (p : V ⟶ A) (q : V ⟶ B), x ∈ Set.range p ∧
      represented.map p ≫ a = represented.map q ≫ b := by
  have : Presheaf.IsLocallySurjective Scheme.fppfTopology b.hom :=
    (Sheaf.isLocallySurjective_iff_epi b).mpr inferInstance
  let w : F.obj.obj (op A) := uliftYonedaEquiv.{u + 1} a.hom
  have h := Presheaf.imageSieve_mem Scheme.fppfTopology b.hom (U := op A) w
  have le : Scheme.fppfTopology.{u} ≤ Scheme.grothendieckTopology @Flat :=
    Scheme.grothendieckTopology_monotone (P := @Flat ⊓ @LocallyOfFinitePresentation) inf_le_left
  obtain ⟨U, hU⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Flat)).mp (le _ h)
  obtain ⟨k, y, rfl⟩ := U.exists_eq x
  obtain ⟨z, hz⟩ := hU _ _ ⟨k⟩
  refine ⟨U.X k, U.f k, z.down, ⟨y, rfl⟩, ?_⟩
  apply Sheaf.hom_ext
  apply uliftYonedaEquiv.{u + 1}.injective
  exact (uliftYonedaEquiv_naturality (X := op A) (Y := op (U.X k)) a.hom (U.f k).op).symm.trans
    (hz.symm.trans (by rfl))

/-- A scheme map over one source space between two of its étale charts is étale. -/
public theorem arrow_etale {U V : EtaleChart X} (i : U ⟶ V) : Etale i.schemeMap := by
  obtain ⟨A, hA⟩ := U.etale _ V.map
  obtain ⟨B, hB⟩ := V.etale _ U.map
  let e := represented.preimageIso (IsPullback.isoIsPullback _ _ (model_square A)
    (model_square B).flip)
  have we : e.hom ≫ B.snd = A.fst := by
    apply represented.map_injective
    rw [Functor.map_comp, show e.hom = _ from represented.preimageIso_hom _,
      Functor.map_preimage, IsPullback.isoIsPullback_hom_fst]
  have hfst : Etale A.fst := by rw [← we]; infer_instance
  let s := represented.preimage ((model_square A).lift (𝟙 _) (represented.map i.schemeMap)
    (by rw [Category.id_comp, i.commutes]))
  have hs : s ≫ A.fst = 𝟙 _ := by
    apply represented.map_injective
    unfold s
    rw [Functor.map_comp, Functor.map_preimage, IsPullback.lift_fst, represented.map_id]
  have ht : s ≫ A.snd = i.schemeMap := by
    apply represented.map_injective
    unfold s
    rw [Functor.map_comp, Functor.map_preimage, IsPullback.lift_snd]
  have : Etale (s ≫ A.fst) := by rw [hs]; infer_instance
  have := Etale.of_comp s A.fst
  rw [← ht]
  infer_instance

/-- Precomposing a chart by an étale scheme morphism gives a representably étale map. -/
public theorem chart_comp_etale (V : EtaleChart X) {A : Scheme.{u}} (p : A ⟶ V.scheme)
    [Etale p] : IsRepresentablyEtale (represented.map p ≫ V.map) := by
  intro B b
  obtain ⟨S, e⟩ := V.etale B b
  let l := pullback.fst p S.fst
  let r := pullback.snd p S.fst
  have sq := ((IsPullback.of_hasPullback p S.fst).map represented).paste_vert (model_square S)
  rw [← Functor.map_comp] at sq
  refine ⟨⟨⟨_, l, r ≫ S.snd, sq.w⟩, sq.isoPullback.isIso_hom⟩, ?_⟩
  unfold r
  infer_instance

private theorem point_chart {K : Type u} [Field K]
    (z : represented.obj (Spec (CommRingCat.of K)) ⟶ (familySpace D T').sheaf) :
    ∃ (V : EtaleChart (familySpace D T')) (W : Scheme.{u}) (a : W ⟶ Spec (CommRingCat.of K))
      (b : W ⟶ V.scheme), Nonempty W ∧ represented.map b ≫ V.map = represented.map a ≫ z := by
  let q := represented.preimage (z ≫ familyProjection D T')
  obtain ⟨A, i, hi, hx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := q default) (by simp)
  have hs : Set.range q ⊆ Set.range i := by
    rintro _ ⟨u, rfl⟩
    rwa [Subsingleton.elim u default]
  let T₀ : FamilyTest D := ⟨Spec A, represented.map i ≫ T'.map⟩
  let g : T₀ ⟶ T' := ⟨i, rfl⟩
  obtain ⟨V, _, hepi⟩ : ∃ V : EtaleChart (familySpace D T₀), IsAffine V.scheme ∧ Epi V.map :=
    D.quasiCompact T₀.scheme T₀.map
  let V' : EtaleChart (familySpace D T') := ⟨V.scheme, V.map ≫ sheafMap (familyMap g),
    chart_forward g (inferInstanceAs (Etale i)) V⟩
  have w : represented.map (IsOpenImmersion.lift i q hs) ≫ represented.map g.schemeMap =
      z ≫ familyProjection D T' := by
    rw [← Functor.map_comp, show IsOpenImmersion.lift i q hs ≫ g.schemeMap = q from
      IsOpenImmersion.lift_fac i q hs]
    exact represented.map_preimage _
  obtain ⟨t, _, ht⟩ := (familySquare g).exists_lift _ _ w
  obtain ⟨W, a, b, ⟨u, _⟩, hb⟩ := lift_epi t V.map default
  refine ⟨V', W, a, b, ⟨u⟩, ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sheafMap (familyMap g)) hb.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (represented.map a ≫ ·) ht)))

/-- Over a proper space situation, any point of the given source chart lies in the image
of an étale refinement mapping to a chart of the target family over the change of test. -/
public theorem chart_refinement (h : T ⟶ T') (U : EtaleChart (familySpace D T)) (x : U.scheme) :
    ∃ (a : PullbackChart (familyMap h)) (j : a.source ⟶ U),
      Etale j.schemeMap ∧ x ∈ Set.range j.schemeMap := by
  let p := U.scheme.fromSpecResidueField x
  let z := represented.map p ≫ U.map ≫ sheafMap (familyMap h)
  obtain ⟨V', W, a, b, ⟨u⟩, hb⟩ := point_chart (K := U.scheme.residueField x) (T' := T') z
  obtain ⟨B, e⟩ := V'.etale U.scheme (U.map ≫ sheafMap (familyMap h))
  have w' : represented.map b ≫ V'.map =
      represented.map (a ≫ p) ≫ U.map ≫ sheafMap (familyMap h) := by
    rw [hb, Functor.map_comp, Category.assoc]
  obtain ⟨d, _, hd⟩ := (model_square B).exists_lift _ _ w'
  let U' : EtaleChart (familySpace D T) :=
    ⟨B.scheme, represented.map B.snd ≫ U.map, chart_comp_etale U _⟩
  let k : U' ⟶ U := ⟨B.snd, rfl⟩
  let c : PullbackChart (familyMap h) := ⟨U', V', B.fst, by
    change (represented.map B.snd ≫ U.map) ≫ sheafMap (familyMap h) = _
    rw [Category.assoc, B.commutes]⟩
  refine ⟨c, k, e, represented.preimage d u, ?_⟩
  have he : represented.preimage d ≫ B.snd = a ≫ p := by
    apply represented.map_injective
    rw [Functor.map_comp, Functor.map_preimage, hd]
  change B.snd (represented.preimage d u) = x
  rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply x _

private def includeChart (V : EtaleChart X) : V.scheme.Etale ⥤ EtaleChart X where
  obj Z := ⟨Z.left, represented.map Z.hom ≫ V.map, chart_comp_etale V Z.hom⟩
  map {Z W} i := ⟨i.left, by rw [← Category.assoc, ← Functor.map_comp,
    MorphismProperty.Over.w i]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem include_eq {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SiteSource X]
    {V : EtaleChart X} (I : ChartRestrictionSource O V) : I.reindex = includeChart V := by
  have obj (Z : V.scheme.Etale) : I.reindex.obj Z = (includeChart V).obj Z := by
    have a := I.scheme_eq Z
    have b := I.object_map Z
    generalize I.reindex.obj Z = W at *
    obtain ⟨S, m, e⟩ := W
    change S = Z.left at a
    subst S
    have : m = represented.map Z.hom ≫ V.map := eq_of_heq b
    subst m
    rfl
  refine CategoryTheory.Functor.ext obj ?_
  intro Z W i
  have aux {A B A' B' : EtaleChart X} (e : A = A') (d : B = B') (a : A ⟶ B) (b : A' ⟶ B')
      (t : HEq a.schemeMap b.schemeMap) : a = eqToHom e ≫ b ≫ eqToHom d.symm := by
    subst A' B'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact chart_ext (eq_of_heq t)
  exact aux (obj Z) (obj W) _ _ (I.map_eq Z W i)

private theorem cover_surj {V : EtaleChart X} {S : Sieve V} (hS : S ∈ smallEtaleTopology X V)
    (x : V.scheme) : ∃ (W : EtaleChart X) (i : W ⟶ V), S i ∧ x ∈ Set.range i.schemeMap := by
  have : (chartForget X).IsContinuous (smallEtaleTopology X) Scheme.etaleTopology := by
    unfold smallEtaleTopology
    infer_instance
  have h := (CoverPreserving.of_isContinuous (chartForget X) (smallEtaleTopology X)
    Scheme.etaleTopology).cover_preserve hS
  obtain ⟨U, hU⟩ := Scheme.mem_grothendieckTopology_iff.mp h
  obtain ⟨k, t, e⟩ := U.exists_eq x
  obtain ⟨W, i, g, hi, w⟩ := hU _ _ ⟨k⟩
  exact ⟨W, i, hi, g t, (congrArg (fun a => a t) w.symm).trans e⟩

private theorem cover_of_surj {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SiteSource X]
    {V : EtaleChart X} (I : ChartRestrictionSource O V) {S : Sieve V}
    (h : ∀ x : V.scheme, ∃ (W : EtaleChart X) (i : W ⟶ V), S i ∧ x ∈ Set.range i.schemeMap) :
    S ∈ smallEtaleTopology X V := by
  choose W i hi ht using h
  have hc : (includeChart V).IsContinuous V.scheme.smallEtaleTopology (smallEtaleTopology X) :=
    (include_eq I) ▸ I.continuous
  let Z : V.scheme.Etale := MorphismProperty.Over.mk ⊤ (𝟙 V.scheme) (by infer_instance)
  let A : V.scheme → V.scheme.Etale := fun x =>
    MorphismProperty.Over.mk ⊤ (i x).schemeMap (arrow_etale _)
  let k (x : V.scheme) : A x ⟶ Z := MorphismProperty.Over.homMk (i x).schemeMap (Category.comp_id _)
  have hZ : Sieve.ofArrows A k ∈ V.scheme.smallEtaleTopology Z := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    exact fun x => Set.mem_iUnion.mpr ⟨x, ht x⟩
  have cov := (CoverPreserving.of_isContinuous (includeChart V)
    V.scheme.smallEtaleTopology (smallEtaleTopology X)).cover_preserve hZ
  rw [Sieve.functorPushforward_ofArrows] at cov
  let e : (includeChart V).obj Z ≅ V := {
    hom := ⟨𝟙 _, rfl⟩
    inv := ⟨𝟙 _, by change represented.map (𝟙 _) ≫ represented.map (𝟙 _) ≫ V.map = _; simp⟩
    hom_inv_id := chart_ext (Category.id_comp _)
    inv_hom_id := chart_ext (Category.id_comp _) }
  have : IsIso e.hom := e.isIso_hom
  apply (GrothendieckTopology.pullback_mem_iff_of_isIso (i := e.hom)).mp
  refine (smallEtaleTopology X).superset_covering ?_ cov
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro x
  let j : (includeChart V).obj (A x) ⟶ W x := ⟨𝟙 _, by
    change represented.map (𝟙 _) ≫ _ = represented.map (i x).schemeMap ≫ V.map
    rw [(i x).commutes]; simp⟩
  change S ((includeChart V).map (k x) ≫ e.hom)
  have w : (includeChart V).map (k x) ≫ e.hom = j ≫ i x :=
    chart_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [w]
  exact S.downward_closed (hi x) j

private theorem natural_square (F : EtaleChart Y ⥤ EtaleChart X)
    (p : F ⋙ chartForget X ⟶ chartForget Y)
    (s : ∀ V, IsPullback (represented.map (p.app V)) (F.obj V).map V.map (sheafMap f))
    {V W : EtaleChart Y} (i : V ⟶ W) :
    IsPullback (F.map i).schemeMap (p.app V) (p.app W) i.schemeMap := by
  have w : (F.map i).schemeMap ≫ p.app W = p.app V ≫ i.schemeMap := p.naturality i
  apply IsPullback.of_map represented w
  apply IsPullback.of_right _ _ (s W).flip
  · rw [(F.map i).commutes, i.commutes]
    exact (s V).flip
  · rw [← Functor.map_comp, ← Functor.map_comp, w]

private theorem compatible (F : EtaleChart Y ⥤ EtaleChart X)
    (p : F ⋙ chartForget X ⟶ chartForget Y)
    (s : ∀ V, IsPullback (represented.map (p.app V)) (F.obj V).map V.map (sheafMap f)) :
    CompatiblePreserving.{u + 1} (smallEtaleTopology X) F := by
  constructor
  intro G Z S x hx U V W a b i j hi hj he
  have := arrow_etale j
  let A := pullback i.schemeMap j.schemeMap
  let l := pullback.fst i.schemeMap j.schemeMap
  let r := pullback.snd i.schemeMap j.schemeMap
  let B : EtaleChart Y := ⟨A, represented.map l ≫ U.map, chart_comp_etale U l⟩
  let L : B ⟶ U := ⟨l, rfl⟩
  let R : B ⟶ V := ⟨r, by
    change represented.map r ≫ V.map = represented.map l ≫ U.map
    rw [← j.commutes, ← i.commutes, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, show l ≫ i.schemeMap = r ≫ j.schemeMap from
        pullback.condition]⟩
  have eq : L ≫ i = R ≫ j := chart_ext pullback.condition
  have w : (a.schemeMap ≫ p.app U) ≫ i.schemeMap = (b.schemeMap ≫ p.app V) ≫ j.schemeMap := by
    rw [Category.assoc, Category.assoc, ← show (F.map i).schemeMap ≫ p.app Z = p.app U ≫
      i.schemeMap from p.naturality i, ← show (F.map j).schemeMap ≫ p.app Z = p.app V ≫
      j.schemeMap from p.naturality j, ← Category.assoc,
      ← Category.assoc, show a.schemeMap ≫ (F.map i).schemeMap = b.schemeMap ≫ (F.map j).schemeMap
        from (chartForget X).congr_map he]
  let k := pullback.lift _ _ w
  obtain ⟨c, hc, hc'⟩ := (natural_square F p s L).exists_lift a.schemeMap k
    (pullback.lift_fst ..).symm
  let d : W ⟶ F.obj B := ⟨c, by
    rw [← (F.map L).commutes, ← Category.assoc, ← Functor.map_comp, hc, a.commutes]⟩
  have ha : d ≫ F.map L = a := chart_ext hc
  have hb : d ≫ F.map R = b := by
    apply chart_ext
    apply (natural_square F p s j).hom_ext
    · exact (chartForget X).congr_map (show (d ≫ F.map R) ≫ F.map j = b ≫ F.map j by
        rw [Category.assoc, ← Functor.map_comp, ← eq, Functor.map_comp, ← Category.assoc, ha, he])
    · change (c ≫ (F.map R).schemeMap) ≫ p.app V = _
      have hR : (F.map R).schemeMap ≫ p.app V = p.app B ≫ r := p.naturality R
      rw [Category.assoc, hR, ← Category.assoc, hc']
      exact pullback.lift_snd ..
  rw [← ha, ← hb, op_comp, op_comp, Functor.map_comp, Functor.map_comp, types_comp_apply,
    types_comp_apply]
  exact congrArg (G.obj.map d.op) (hx L R hi hj eq)

private def familyCharts {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (R : ChartRestrictionSystem O) (h : T ⟶ T') : Cartesian (familyMap h) := by
  choose B p s using chart_exists h
  have lift {V W : EtaleChart (familySpace D T')} (i : V ⟶ W) :
      ∃! k : B V ⟶ B W, k.schemeMap ≫ p W = p V ≫ i.schemeMap := by
    obtain ⟨t, ht, ht'⟩ := (s W).exists_lift (represented.map (p V ≫ i.schemeMap)) (B V).map
      (by rw [Functor.map_comp, Category.assoc, i.commutes]; exact (s V).w)
    let k : B V ⟶ B W := ⟨represented.preimage t, by rw [Functor.map_preimage, ht']⟩
    have hk : represented.map k.schemeMap = t := represented.map_preimage _
    refine ⟨k, represented.map_injective (by rw [Functor.map_comp, hk, ht]), ?_⟩
    intro l hl
    apply chart_ext
    apply represented.map_injective
    apply (s W).hom_ext
    · rw [hk, ht, ← Functor.map_comp, hl]
    · rw [l.commutes, k.commutes]
  let F : EtaleChart (familySpace D T') ⥤ EtaleChart (familySpace D T) := {
    obj := B
    map := fun i => (lift i).choose
    map_id := fun V => ((lift (𝟙 V)).unique (lift _).choose_spec.1
      ((Category.id_comp (p V)).trans (Category.comp_id _).symm))
    map_comp := fun {U V W} i j => by
      refine (lift (i ≫ j)).unique (lift _).choose_spec.1 ?_
      change ((lift i).choose.schemeMap ≫ (lift j).choose.schemeMap) ≫ p W =
        p U ≫ i.schemeMap ≫ j.schemeMap
      rw [Category.assoc, (lift j).choose_spec.1, ← Category.assoc, (lift i).choose_spec.1,
        Category.assoc] }
  let π : F ⋙ chartForget _ ⟶ chartForget _ := ⟨p, fun _ _ i => (lift i).choose_spec.1⟩
  refine ⟨F, π, s, Functor.isContinuous_of_coverPreserving (compatible F π s) ⟨?_⟩⟩
  intro V S hS
  apply cover_of_surj (R.chart _ (F.obj V))
  intro x
  obtain ⟨W, i, hi, y, hy⟩ := cover_surj hS (p V x)
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (natural_square F π s i) x y hy.symm
  exact ⟨F.obj W, F.map i, Presieve.image_mem_functorPushforward _ _ hi, z, hz⟩

namespace Cartesian
variable (C : Cartesian f)

private def test (V : EtaleChart Y) : PullbackChart f :=
  ⟨C.base.obj V, V, C.proj.app V, (C.square V).w.symm⟩

private theorem ext_proj {U : EtaleChart X} {V : EtaleChart Y}
    {i j : U ⟶ C.base.obj V}
    (h : i.schemeMap ≫ C.proj.app V = j.schemeMap ≫ C.proj.app V) : i = j := by
  apply chart_ext
  apply represented.map_injective
  apply (C.square V).hom_ext
  · rw [← Functor.map_comp, ← Functor.map_comp, h]
  · rw [i.commutes, j.commutes]

private def factor (A : PullbackChart f) : A.source ⟶ C.base.obj A.target where
  schemeMap := represented.preimage ((C.square A.target).lift (represented.map A.schemeMap)
    A.source.map A.commutes.symm)
  commutes := by rw [Functor.map_preimage, IsPullback.lift_snd]

private theorem factor_proj (A : PullbackChart f) :
    (C.factor A).schemeMap ≫ C.proj.app A.target = A.schemeMap := by
  apply represented.map_injective
  dsimp only [factor]
  rw [Functor.map_comp, Functor.map_preimage, IsPullback.lift_fst]

private theorem factor_test (V : EtaleChart Y) : C.factor (C.test V) = 𝟙 (C.base.obj V) := by
  apply C.ext_proj
  exact (C.factor_proj (C.test V)).trans (Category.id_comp _).symm

private theorem factor_naturality {A B : PullbackChart f} (i : PullbackChartHom A B) :
    i.source ≫ C.factor B = C.factor A ≫ C.base.map i.target := by
  apply C.ext_proj
  change (i.source.schemeMap ≫ (C.factor B).schemeMap) ≫ C.proj.app B.target =
    ((C.factor A).schemeMap ≫ (C.base.map i.target).schemeMap) ≫ C.proj.app B.target
  have w : (C.base.map i.target).schemeMap ≫ C.proj.app B.target =
      C.proj.app A.target ≫ i.target.schemeMap := C.proj.naturality i.target
  rw [Category.assoc, factor_proj, Category.assoc, w, ← Category.assoc, factor_proj, i.commutes]

attribute [local instance] continuous
variable [SiteSource X] [SiteSource Y]

private def ringMap : structureRing Y ⟶
    (C.base.sheafPushforwardContinuous RingCat.{u} (smallEtaleTopology Y)
      (smallEtaleTopology X)).obj (structureRing X) where
  hom := Functor.whiskerRight (NatTrans.op C.proj) (Scheme.Γ ⋙ forget₂ CommRingCat RingCat)

private abbrev push := SheafOfModules.pushforward.{u} C.ringMap

variable {M : Modules Y} {N : Modules X}

private def restrict (a : CompatibleLocalMaps f M N) : M ⟶ C.push.obj N where
  val := {
    app := fun V => a.map (C.test V.unop)
    naturality := fun {U V} i => by
      ext x
      let j : PullbackChartHom (C.test V.unop) (C.test U.unop) :=
        ⟨C.base.map i.unop, i.unop, C.proj.naturality i.unop⟩
      exact congr($(a.naturality _ _ j) x) }

private def extend (a : M ⟶ C.push.obj N) : CompatibleLocalMaps f M N where
  map A := a.val.app (op A.target) ≫
    (ModuleCat.restrictScalars (C.test A.target).ringMap.hom).map (N.val.map (C.factor A).op) ≫
    (ModuleCat.restrictScalarsComp' _ _ A.ringMap.hom (by
      change ((forget₂ CommRingCat RingCat).map (Scheme.Γ.map A.schemeMap.op)).hom = _
      rw [← C.factor_proj A, op_comp, Functor.map_comp, Functor.map_comp]
      rfl)).inv.app _
  naturality A B i := by
    ext x
    change N.val.presheaf.map (C.factor A).op (a.val.app (op A.target)
      (M.val.map i.target.op x)) = N.val.presheaf.map i.source.op
        (N.val.presheaf.map (C.factor B).op (a.val.app (op B.target) x))
    rw [PresheafOfModules.naturality_apply]
    have w := congrArg (fun k => N.val.presheaf.map k.op) (C.factor_naturality i)
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at w
    exact congr($(w.symm) (a.val.app (op B.target) x))

private def equiv (M : Modules Y) (N : Modules X) :
    CompatibleLocalMaps f M N ≃ (M ⟶ C.push.obj N) where
  toFun := C.restrict
  invFun := C.extend
  left_inv a := by
    have w (A : PullbackChart f) : (C.extend (C.restrict a)).map A = a.map A := by
      let i : PullbackChartHom A (C.test A.target) :=
        ⟨C.factor A, 𝟙 _, (C.factor_proj A).trans (Category.comp_id _).symm⟩
      have t := a.naturality _ _ i
      have e : M.val.presheaf.map i.target.op = 𝟙 _ := M.val.presheaf.map_id _
      erw [e, Category.id_comp] at t
      ext x
      exact congr($(t.symm) x)
    generalize C.extend (C.restrict a) = b at *
    cases a
    cases b
    congr
    exact funext w
  right_inv a := by
    ext V x
    change N.val.presheaf.map (C.factor (C.test V.unop)).op (a.val.app V x) = _
    rw [factor_test]
    exact congr($(N.val.presheaf.map_id (op (C.base.obj V.unop))) (a.val.app V x))

private def adjunction (P : ModulePullbackSource f) : P.functor ⊣ C.push := by
  let E := fun M N => (P.homEquiv M N).trans (C.equiv M N)
  have left {M M' : Modules Y} {N : Modules X} (a : M ⟶ M') (b : P.functor.obj M' ⟶ N) :
      E M N (P.functor.map a ≫ b) = a ≫ E M' N b := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    change (P.homEquiv M N (P.functor.map a ≫ b)).map (C.test V.unop) =
      a.val.app (op (C.test V.unop).target) ≫ (P.homEquiv M' N b).map (C.test V.unop)
    rw [P.hom_formula, P.hom_formula, ← Category.assoc,
      P.unit_naturality M M' a (C.test V.unop), Category.assoc]
    rfl
  refine Adjunction.mkOfHomEquiv ⟨E, ?_, ?_⟩
  · intro M M' N a b
    apply (E M N).injective
    rw [Equiv.apply_symm_apply, left, Equiv.apply_symm_apply]
  · intro M N N' a b
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    change (P.homEquiv M N' (a ≫ b)).map (C.test V.unop) =
      (P.homEquiv M N a).map (C.test V.unop) ≫ (C.push.map b).val.app V
    rw [P.hom_formula, P.hom_formula, Category.assoc]
    rfl

private def compose {Z : SourceSpace.{u}} {g : Y ⟶ Z} (B : Cartesian g) : Cartesian (f ≫ g) where
  base := B.base ⋙ C.base
  proj := Functor.whiskerLeft B.base C.proj ≫ B.proj
  square V := by
    change IsPullback (represented.map (C.proj.app (B.base.obj V) ≫ B.proj.app V)) _ _ _
    rw [Functor.map_comp]
    exact (C.square (B.base.obj V)).paste_horiz (B.square V)
  continuous := Functor.isContinuous_comp _ _ _ (smallEtaleTopology Y) _

/-- Use `SheafOfModules.pushforwardComp` with the equality of the ring maps to avoid
unfolding the composite pushforwards on all sheaves. -/
private def pushCompose {Z : SourceSpace.{u}} [SiteSource Z] {g : Y ⟶ Z} (B : Cartesian g) :
    C.push ⋙ B.push ≅ (C.compose B).push := by
  letI : (B.base ⋙ C.base).IsContinuous (smallEtaleTopology Z) (smallEtaleTopology X) :=
    (C.compose B).continuous
  refine SheafOfModules.pushforwardComp B.ringMap C.ringMap ≪≫
    SheafOfModules.pushforwardCongr ?_
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let l := C.proj.app (B.base.obj V.unop)
  let r := B.proj.app V.unop
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map r.op) ≫
    (forget₂ CommRingCat RingCat).map (Scheme.Γ.map l.op) =
      (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (l ≫ r).op)
  rw [op_comp, Functor.map_comp, Functor.map_comp]

end Cartesian

/-- Family maps respect composition of changes of test. -/
public theorem family_comp (g : T ⟶ T') (h : T' ⟶ T'') :
    familyMap (g ≫ h) = familyMap g ≫ familyMap h := by
  change sheafMap (familyMap (g ≫ h)) = sheafMap (familyMap g) ≫ sheafMap (familyMap h)
  dsimp only [familyMap, sheafMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [cancel_epi, ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), cancel_mono]
  apply pullback.hom_ext <;> simp [show (g ≫ h).schemeMap = g.schemeMap ≫ h.schemeMap from rfl]

section Restriction

variable (U : EtaleChart X)

private theorem inclusion_cocontinuous :
    (includeChart U).IsCocontinuous U.scheme.smallEtaleTopology (smallEtaleTopology X) := by
  constructor
  intro V S hS
  have lift (x : V.left) : ∃ (W : U.scheme.Etale) (j : W ⟶ V),
      S ((includeChart U).map j) ∧ x ∈ Set.range j.left := by
    obtain ⟨A, a, ha, hx⟩ := cover_surj hS x
    have := arrow_etale a
    let W : U.scheme.Etale := MorphismProperty.Over.mk ⊤ (a.schemeMap ≫ V.hom) (by infer_instance)
    let j : W ⟶ V := MorphismProperty.Over.homMk a.schemeMap rfl
    let b : (includeChart U).obj W ⟶ A := ⟨𝟙 _, by
      change represented.map (𝟙 _) ≫ A.map = represented.map (a.schemeMap ≫ V.hom) ≫ U.map
      have w : represented.map a.schemeMap ≫ represented.map V.hom ≫ U.map = A.map := a.commutes
      rw [Functor.map_comp, Category.assoc, w, represented.map_id, Category.id_comp]⟩
    refine ⟨W, j, ?_, hx⟩
    rw [show (includeChart U).map j = b ≫ a from chart_ext (Category.id_comp _).symm]
    exact S.downward_closed ha b
  choose W j hj ht using lift
  refine U.scheme.smallEtaleTopology.superset_covering ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff j).mpr ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact hj
  · exact Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr ⟨x, ht x⟩

/-- Direct image on tests along a single chart, right adjoint to its inclusion. -/
private structure ChartDirect where
  G : EtaleChart X ⥤ U.scheme.Etale
  adj : includeChart U ⊣ G
  square : ∀ V, IsPullback (represented.map (adj.counit.app V).schemeMap)
    (represented.map (G.obj V).hom) V.map U.map

private def chartDirect : ChartDirect U := by
  choose A hA using fun V : EtaleChart X => V.etale U.scheme U.map
  let G (V : EtaleChart X) : U.scheme.Etale := MorphismProperty.Over.mk ⊤ (A V).snd (hA V)
  let π (V : EtaleChart X) : (includeChart U).obj (G V) ⟶ V := ⟨(A V).fst, (A V).commutes⟩
  have lift (Z : U.scheme.Etale) (V : EtaleChart X) (a : (includeChart U).obj Z ⟶ V) :
      ∃! b : Z ⟶ G V, (includeChart U).map b ≫ π V = a := by
    obtain ⟨t, e, d⟩ := (model_square (A V)).exists_lift (represented.map a.schemeMap)
      (represented.map Z.hom) a.commutes
    let b : Z ⟶ G V := MorphismProperty.Over.homMk (represented.preimage t)
      (represented.map_injective (by rw [Functor.map_comp, Functor.map_preimage]; exact d))
    refine ⟨b, chart_ext (represented.map_injective ?_), ?_⟩
    · change represented.map (represented.preimage t ≫ (A V).fst) = _
      rw [Functor.map_comp, Functor.map_preimage, e]
    · intro c hc
      apply MorphismProperty.Over.Hom.ext
      apply represented.map_injective
      change represented.map c.left = represented.map (represented.preimage t)
      rw [Functor.map_preimage]
      apply (model_square (A V)).hom_ext
      · rw [e, ← Functor.map_comp]
        exact congrArg represented.map ((chartForget X).congr_map hc)
      · rw [d, ← Functor.map_comp]
        exact congrArg represented.map (MorphismProperty.Over.w c)
  let E (Z : U.scheme.Etale) (V : EtaleChart X) :
      ((includeChart U).obj Z ⟶ V) ≃ (Z ⟶ G V) := {
    toFun a := (lift Z V a).choose
    invFun b := (includeChart U).map b ≫ π V
    left_inv a := (lift Z V a).choose_spec.1
    right_inv b := ((lift Z V _).choose_spec.2 b rfl).symm }
  have natural : ∀ Z' Z V i a, E Z' V ((includeChart U).map i ≫ a) = i ≫ E Z V a := by
    intro Z' Z V i a
    apply (E Z' V).symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = (includeChart U).map (i ≫ E Z V a) ≫ π V
    rw [Functor.map_comp, Category.assoc, show (includeChart U).map (E Z V a) ≫ π V = a from
      (E Z V).symm_apply_apply a]
  refine ⟨Adjunction.rightAdjointOfEquiv E natural, Adjunction.adjunctionOfEquivRight E natural, ?_⟩
  intro V
  change IsPullback (represented.map ((includeChart U).map (𝟙 (G V)) ≫ π V).schemeMap)
    (represented.map (G V).hom) V.map U.map
  rw [(includeChart U).map_id, Category.id_comp]
  exact model_square (A V)

namespace ChartDirect

variable {U} (A : ChartDirect U) [SiteSource X]
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S}

private instance continuous : A.G.IsContinuous (smallEtaleTopology X)
    U.scheme.smallEtaleTopology := by
  have := inclusion_cocontinuous U
  exact A.adj.isContinuous_of_isCocontinuous _ _

private def ringMap (O : ∀ S : Scheme.{u}, EtaleStructureSource S) : structureRing X ⟶
    (A.G.sheafPushforwardContinuous RingCat.{u} (smallEtaleTopology X)
      U.scheme.smallEtaleTopology).obj (etaleStructureRing O U.scheme) where
  hom := Functor.whiskerRight (NatTrans.op A.adj.counit) (structureRing X).obj

private abbrev push (O : ∀ S : Scheme.{u}, EtaleStructureSource S) :=
  SheafOfModules.pushforward.{u} (A.ringMap O)

private theorem adjunction (I : ChartRestrictionSource O U) :
    Nonempty (chartModuleRestriction I ⊣ A.push O) := by
  have e := include_eq I
  obtain ⟨F, h, oh, mh, φ, hφ⟩ := I
  change F = includeChart U at e
  subst F
  have h₁ : φ.hom = 𝟙 (etaleStructurePresheaf U.scheme) := by
    apply NatTrans.ext
    funext Z
    have w := hφ Z.unop
    change φ.hom.app Z = _ at w
    rw [w]
    change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 _)) = 𝟙 _
    rw [Scheme.Γ.map_id, (forget₂ CommRingCat RingCat).map_id]
  refine ⟨SheafOfModules.pushforwardPushforwardAdj A.adj φ (A.ringMap O) ?_ ?_⟩
  · rw [h₁]
    exact (Category.comp_id _).symm
  · rw [h₁]
    apply NatTrans.ext
    funext Z
    let t := A.adj.unit.app Z.unop
    let g := A.adj.counit.app ((includeChart U).obj Z.unop)
    have w : t.left ≫ g.schemeMap = 𝟙 Z.unop.left :=
      (chartForget X).congr_map (A.adj.left_triangle_components Z.unop)
    let Γ := Scheme.Γ ⋙ forget₂ CommRingCat RingCat
    change 𝟙 _ ≫ Γ.map g.schemeMap.op ≫ Γ.map t.left.op = 𝟙 _
    rw [Category.id_comp, ← Γ.map_comp, ← op_comp, w]
    exact Γ.map_id _

end ChartDirect

end Restriction

/-- Restriction along a prescribed chart inclusion has a right adjoint obtained by
pushing modules forward along a continuous functor of sites with its structure-ring map. -/
public theorem restriction_adjoint {O : ∀ S : Scheme.{u}, EtaleStructureSource S}
    [SiteSource X] {U : EtaleChart X} (I : ChartRestrictionSource O U) :
    ∃ (G : EtaleChart X ⥤ U.scheme.Etale)
      (_ : G.IsContinuous (smallEtaleTopology X) U.scheme.smallEtaleTopology)
      (φ : structureRing X ⟶ (G.sheafPushforwardContinuous RingCat.{u} (smallEtaleTopology X)
        U.scheme.smallEtaleTopology).obj (etaleStructureRing O U.scheme)),
      Nonempty (chartModuleRestriction I ⊣ SheafOfModules.pushforward.{u} φ) :=
  ⟨(chartDirect U).G, (chartDirect U).continuous, (chartDirect U).ringMap O,
    (chartDirect U).adjunction I⟩

/-- Given the source theory and chart restrictions, restriction along
all étale charts jointly reflects isomorphisms of sheaves of modules. -/
public theorem detect_restriction {O : ∀ S : Scheme.{u}, EtaleStructureSource S}
    [SourceTheory.{u}] (R : ChartRestrictionSystem O) {M N : Modules X} (g : M ⟶ N)
    (h : ∀ V, IsIso ((chartModuleRestriction (R.chart X V)).map g)) : IsIso g := by
  rw [← isIso_iff_of_reflects_iso g (SheafOfModules.toSheaf (structureRing X)),
    ← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _)]
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro V
  let Z : V.unop.scheme.Etale := MorphismProperty.Over.mk ⊤ (𝟙 _) (by infer_instance)
  have e : (R.chart X V.unop).reindex.obj Z = V.unop := by
    rw [include_eq]
    change EtaleChart.mk _ (represented.map (𝟙 _) ≫ V.unop.map) _ = V.unop
    simp
  let T := chartModuleRestriction (R.chart X V.unop) ⋙
    SheafOfModules.toSheaf (etaleStructureRing O V.unop.scheme) ⋙ sheafToPresheaf _ _ ⋙
      (evaluation _ _).obj (op Z)
  have i : IsIso (T.map g) := by
    dsimp only [T, Functor.comp_map]
    infer_instance
  change IsIso (((PresheafOfModules.toPresheaf _).map g.val).app
    (op ((R.chart X V.unop).reindex.obj Z))) at i
  rw [e] at i
  exact i

section Comparison

variable {S : Scheme.{u}} {m : represented.obj S ⟶ Y.sheaf}
    {F G : EtaleChart Y ⥤ S.Etale}
    (p : ∀ V, (F.obj V).left ⟶ V.scheme) (q : ∀ V, (G.obj V).left ⟶ V.scheme)
    (hp : ∀ V, IsPullback (represented.map (p V)) (represented.map (F.obj V).hom) V.map m)
    (hq : ∀ V, IsPullback (represented.map (q V)) (represented.map (G.obj V).hom) V.map m)

include hp hq in
private theorem compare_sites
    (np : ∀ {V W} (i : V ⟶ W), (F.map i).left ≫ p W = p V ≫ i.schemeMap)
    (nq : ∀ {V W} (i : V ⟶ W), (G.map i).left ≫ q W = q V ≫ i.schemeMap) :
    ∃ e : F ≅ G, ∀ V, (e.hom.app V).left ≫ q V = p V := by
  let l (V : EtaleChart Y) := IsPullback.isoIsPullback _ _ (hp V) (hq V)
  let k (V : EtaleChart Y) := represented.preimageIso (l V)
  have hk (V) : represented.map (k V).hom = (l V).hom := represented.map_preimage _
  have w (V) : (k V).hom ≫ (G.obj V).hom = (F.obj V).hom := by
    apply represented.map_injective
    rw [Functor.map_comp, hk]
    exact IsPullback.isoIsPullback_hom_snd ..
  have wp (V) : (k V).hom ≫ q V = p V := by
    apply represented.map_injective
    rw [Functor.map_comp, hk]
    exact IsPullback.isoIsPullback_hom_fst ..
  let e (V) : F.obj V ≅ G.obj V := MorphismProperty.Over.isoMk (k V) (w V)
  refine ⟨NatIso.ofComponents e ?_, wp⟩
  intro V W i
  apply MorphismProperty.Over.Hom.ext
  change (F.map i).left ≫ (k W).hom = (k V).hom ≫ (G.map i).left
  apply represented.map_injective
  apply (hq W).hom_ext
  · rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, wp, np, Category.assoc, nq,
      ← Category.assoc, wp]
  · rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, w, MorphismProperty.Over.w,
      Category.assoc, MorphismProperty.Over.w, w]

variable {U : EtaleChart X} {V : EtaleChart Y} (i : U.scheme ⟶ V.scheme)
    (hi : U.map ≫ sheafMap f = represented.map i ≫ V.map)
    (C : Cartesian f) (A : ChartDirect U) (B : ChartDirect V)

include hi in
private theorem compare_bases : ∃ e : B.G ⋙ etaleBaseChange i ≅ C.base ⋙ A.G, ∀ W,
    (e.hom.app W).left ≫ (A.adj.counit.app (C.base.obj W)).schemeMap ≫ C.proj.app W =
      pullback.fst (B.G.obj W).hom i ≫ (B.adj.counit.app W).schemeMap := by
  refine compare_sites (m := U.map ≫ sheafMap f)
    (F := B.G ⋙ etaleBaseChange i) (G := C.base ⋙ A.G)
    (fun W => pullback.fst (B.G.obj W).hom i ≫ (B.adj.counit.app W).schemeMap)
    (fun W => (A.adj.counit.app (C.base.obj W)).schemeMap ≫ C.proj.app W) ?_ ?_ ?_ ?_
  · intro W
    rw [hi, Functor.map_comp]
    exact ((IsPullback.of_hasPullback (B.G.obj W).hom i).map represented).paste_horiz (B.square W)
  · intro W
    rw [Functor.map_comp]
    exact (A.square (C.base.obj W)).paste_horiz (C.square W)
  · intro W Z j
    have n : (B.G.map j).left ≫ (B.adj.counit.app Z).schemeMap =
        (B.adj.counit.app W).schemeMap ≫ j.schemeMap :=
      (chartForget Y).congr_map (B.adj.counit.naturality j)
    have r : ((B.G ⋙ etaleBaseChange i).map j).left ≫ pullback.fst (B.G.obj Z).hom i =
        pullback.fst (B.G.obj W).hom i ≫ (B.G.map j).left := pullback.lift_fst ..
    rw [← Category.assoc, r, Category.assoc, n, Category.assoc]
  · intro W Z j
    have n : (A.G.map (C.base.map j)).left ≫ (A.adj.counit.app (C.base.obj Z)).schemeMap =
        (A.adj.counit.app (C.base.obj W)).schemeMap ≫ (C.base.map j).schemeMap :=
      (chartForget X).congr_map (A.adj.counit.naturality (C.base.map j))
    have r : (C.base.map j).schemeMap ≫ C.proj.app Z = C.proj.app W ≫ j.schemeMap :=
      C.proj.naturality j
    rw [Functor.comp_map, ← Category.assoc, n, Category.assoc, r, Category.assoc]

include hi in
private theorem compare_push [SiteSource X] [SiteSource Y]
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} (L : EtalePullbackSystem O) :
    Nonempty (A.push O ⋙ C.push ≅
      EtaleComplexesPullbackCoherence.etaleModulePushforward (L.ringed i) ⋙ B.push O) := by
  obtain ⟨e, he⟩ := compare_bases i hi C A B
  have := C.continuous
  have := (L.ringed i).continuous
  have := Functor.isContinuous_comp C.base A.G (smallEtaleTopology Y) (smallEtaleTopology X)
    U.scheme.smallEtaleTopology
  have := Functor.isContinuous_comp B.G (etaleBaseChange i) (smallEtaleTopology Y)
    V.scheme.smallEtaleTopology U.scheme.smallEtaleTopology
  refine ⟨SheafOfModules.pushforwardComp C.ringMap (A.ringMap O) ≪≫ ?_ ≪≫
    (SheafOfModules.pushforwardComp (B.ringMap O) (L.ringed i).ringMap).symm⟩
  apply SheafOfModules.pushforwardCongr₂ _ e
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  let Γ := Scheme.Γ ⋙ forget₂ CommRingCat RingCat
  change (Γ.map (C.proj.app W.unop).op ≫
    Γ.map (A.adj.counit.app (C.base.obj W.unop)).schemeMap.op) ≫ Γ.map (e.hom.app W.unop).left.op =
      Γ.map (B.adj.counit.app W.unop).schemeMap.op ≫
        (L.ringed i).ringMap.hom.app (op (B.G.obj W.unop))
  rw [(L.ringed i).ringMap_eq]
  exact (show _ = _ by
    change (Γ.map (C.proj.app W.unop).op ≫
      Γ.map (A.adj.counit.app (C.base.obj W.unop)).schemeMap.op) ≫
        Γ.map (e.hom.app W.unop).left.op =
          Γ.map (B.adj.counit.app W.unop).schemeMap.op ≫
            Γ.map (pullback.fst (B.G.obj W.unop).hom i).op
    rw [← Γ.map_comp, ← Γ.map_comp, ← Γ.map_comp, ← op_comp, ← op_comp, ← op_comp, he])

end Comparison

private def cartesianId (X : SourceSpace.{u}) : Cartesian (𝟙 X) where
  base := 𝟭 _
  proj := 𝟙 (chartForget X)
  square V := by
    change IsPullback (represented.map (𝟙 V.scheme)) V.map V.map (𝟙 X.sheaf)
    rw [represented.map_id]
    exact IsPullback.id_horiz V.map
  continuous := inferInstance

/-- For an arrow of charts, the prescribed restriction to its source is isomorphic to
restriction to its target followed by the scheme inverse image. -/
public theorem restriction_map {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SiteSource X]
    {U V : EtaleChart X} (a : U ⟶ V) (L : EtalePullbackSystem O)
    (I : ChartRestrictionSource O U) (I' : ChartRestrictionSource O V) :
    Nonempty (chartModuleRestriction I ≅ chartModuleRestriction I' ⋙
      etaleModulePullback (L.ringed a.schemeMap)) := by
  let A := chartDirect U
  let B := chartDirect V
  obtain ⟨r⟩ := A.adjunction I
  obtain ⟨s⟩ := B.adjunction I'
  obtain ⟨e⟩ := compare_push (f := 𝟙 X) a.schemeMap
    (show U.map ≫ sheafMap (𝟙 X) = represented.map a.schemeMap ≫ V.map by
      rw [a.commutes]; exact Category.comp_id _) (cartesianId X) A B L
  have h : (cartesianId X).ringMap = 𝟙 (structureRing X) := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext Z
    exact (structureRing X).obj.map_id Z
  let j : (cartesianId X).push ≅ 𝟭 (Modules X) :=
    SheafOfModules.pushforwardCongr (F := 𝟭 (EtaleChart X)) (S := structureRing X)
      (R := structureRing X) h ≪≫ SheafOfModules.pushforwardId (structureRing X)
  exact ⟨Adjunction.leftAdjointUniq (r.ofNatIsoRight ((Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ j.symm ≪≫ e))
    (s.comp (EtaleComplexesPullbackCoherence.etalePullPushAdjunction (L.ringed _)))⟩

variable [SourceTheory.{u}] (P : PullbackSystem.{u})

/-- For two successive changes of test in a proper space situation, the given module
pullbacks compose up to natural isomorphism in the presence of normalized chart restrictions. -/
public theorem rawComp {O : ∀ S : Scheme.{u}, EtaleStructureSource S}
    (R : ChartRestrictionSystem O) (g : T ⟶ T') (h : T' ⟶ T'') :
    Nonempty ((P.module (familyMap h)).functor ⋙ (P.module (familyMap g)).functor ≅
      (P.module (familyMap (g ≫ h))).functor) := by
  rw [family_comp]
  let A := familyCharts R g
  let B := familyCharts R h
  exact ⟨Adjunction.leftAdjointCompIso (B.adjunction (P.module _)) (A.adjunction (P.module _))
    ((A.compose B).adjunction (P.module _)) (A.pushCompose B)⟩

/-- On a square of charts over a change of test, restricting the inverse image agrees with
scheme inverse image of the restriction, for the given normalized ringed maps and restrictions. -/
public theorem rawChart {O : ∀ S : Scheme.{u}, EtaleStructureSource S}
    (L : EtalePullbackSystem O) (R : ChartRestrictionSystem O) (h : T ⟶ T')
    (a : PullbackChart (familyMap h)) :
    Nonempty ((P.module (familyMap h)).functor ⋙ chartModuleRestriction (R.chart _ a.source) ≅
      chartModuleRestriction (R.chart _ a.target) ⋙
        etaleModulePullback (L.ringed a.schemeMap)) := by
  let C := familyCharts R h
  let A := chartDirect a.source
  let B := chartDirect a.target
  obtain ⟨r⟩ := A.adjunction (R.chart _ a.source)
  obtain ⟨s⟩ := B.adjunction (R.chart _ a.target)
  obtain ⟨e⟩ := compare_push a.schemeMap a.commutes C A B L
  exact ⟨Adjunction.leftAdjointUniq (((C.adjunction (P.module _)).comp r).ofNatIsoRight e)
    (s.comp (EtaleComplexesPullbackCoherence.etalePullPushAdjunction (L.ringed _)))⟩

end MathlibExt.AlgebraicGeometry.SpaceFamily
