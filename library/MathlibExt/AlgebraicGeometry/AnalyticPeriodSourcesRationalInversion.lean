/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticCoefficientPeriodScalars
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Rational coefficients on the analytic pro-étale site

The full continuous rational coefficient sheaf is the localization at `p` of the
integral coefficient sheaf, compatibly with the inclusion of coefficients.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AnalyticPeriodSources

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite Filter Topology
open MathlibExt.AlgebraicGeometry AnalyticTateAdicModels AnalyticDiamondEtaleSites
open AnalyticProObjectSites AnalyticProEtaleCoefficientSources AnalyticCoefficientPeriodScalars
open MathlibExt.CategoryTheory.SheafScalarQuotients

variable (p : ℕ) [Fact p.Prime] (X : AnalyticAdicSpace p) (P : PointRealization p X)

section Valuations

open AffineAdicSpectra ValuativeRel

variable {p : ℕ} {α : Type} (l : Ultrafilter α) {A B : TatePair p}

-- A comparison at the limit ignores elements smaller than every unit.
private def Realizes (f : α → A.Space) (x : A.Space) : Prop :=
  ∀ a b : A.ring, x.1.relation.vle a b ↔
    (∃ u : A.ringˣ, ∀ᶠ i in (l : Filter α), (f i).1.relation.vle u a) →
      ∀ᶠ i in (l : Filter α), (f i).1.relation.vle a b

private theorem realizes_exists (f : α → A.Space) : ∃ x, Realizes l f x := by
  let v : ValuativeRel A.ring := {
    vle a b := ∀ᶠ i in (l : Filter α), (f i).1.relation.vle a b
    vle_total a b := Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun i => (f i).1.relation.vle_total a b)
    vle_trans h k := (h.and k).mono fun i e => (f i).1.relation.vle_trans e.1 e.2
    vle_add h k := (h.and k).mono fun i e => (f i).1.relation.vle_add e.1 e.2
    mul_vle_mul_left h z := h.mono fun i e => (f i).1.relation.mul_vle_mul_left e z
    vle_mul_cancel h k := ((Ultrafilter.eventually_not.mpr h).and k).mono fun i e =>
      (f i).1.relation.vle_mul_cancel e.1 e.2
    not_vle_one_zero h := by
      obtain ⟨i, hi⟩ := h.exists
      exact (f i).1.relation.not_vle_one_zero hi
    vle_mul_comm := Eventually.of_forall fun i => (f i).1.relation.vle_mul_comm }
  have bounded (a : A.ring) (h : a ∈ A.plus) : a ≤ᵥ 1 :=
    Eventually.of_forall fun i => (f i).2.2 a h
  have small : (A.parameter : A.ring) <ᵥ 1 := by
    apply Ultrafilter.eventually_not.mp
    refine Eventually.of_forall fun i hi => ?_
    let w := (f i).1.relation
    obtain ⟨n, hn⟩ := (A.parameter_nilpotent.eventually
      (((f i).2.1 1).mem_nhds (zero_vlt_one (R := A.ring)))).exists
    exact hn (by simpa using pow_vle_pow hi n)
  let pos (a : A.ring) := ∃ u : A.ringˣ, (u : A.ring) ≤ᵥ a
  have nz (u : A.ringˣ) : (0 : A.ring) <ᵥ (u : A.ring) := by
    intro h
    exact not_vle_one_zero (R := A.ring) (by simpa using mul_vle_mul_left h (↑u⁻¹ : A.ring))
  have mono {x y : A.ring} (hx : pos x) (h : x ≤ᵥ y) : pos y := by
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, hu.trans h⟩
  let w : ValuativeRel A.ring := {
    vle a b := pos a → a ≤ᵥ b
    vle_total x y := (vle_total x y).imp (fun h _ => h) (fun h _ => h)
    vle_trans h k hx := (h hx).trans (k (mono hx (h hx)))
    vle_add {x y z} h k hxy := by
      rcases vle_add_cases x y with a | a
      · exact a.trans (h (mono hxy a))
      · exact a.trans (k (mono hxy a))
    mul_vle_mul_left {x y} h z hxz := by
      obtain ⟨u, hu⟩ := hxz
      have ht := A.parameter_nilpotent.const_mul z
      rw [mul_zero] at ht
      obtain ⟨n, hn⟩ := (ht.eventually (A.plus_open.mem_nhds A.plus.zero_mem)).exists
      apply mul_vle_mul_left (h ⟨u * A.parameter ^ n, ?_⟩)
      have e := (mul_vle_mul_left hu ((A.parameter : A.ring) ^ n)).trans
        (by rw [mul_assoc]; exact mul_vle_mul_right (bounded _ hn) x :
          x * z * (A.parameter : A.ring) ^ n ≤ᵥ x * 1)
      simpa using e
    vle_mul_cancel {x y z} hz h hx := by
      have hpos : pos z := by by_contra hn; exact hz fun a => (hn a).elim
      obtain ⟨u, hu⟩ := hx
      obtain ⟨d, hd⟩ := hpos
      exact vle_mul_cancel ((nz d).trans_vle hd) (h ⟨u * d, mul_vle_mul hu hd⟩)
    not_vle_one_zero h := not_vle_one_zero (R := A.ring) (h ⟨1, vle_rfl⟩)
    vle_mul_comm _ := vle_mul_comm }
  refine ⟨⟨⟨w⟩, ?_, fun a ha _ => bounded a ha⟩, fun _ _ => Iff.rfl⟩
  intro b
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let : ValuativeRel A.ring := v
  change ¬ (pos b → b ≤ᵥ a) at ha
  obtain ⟨⟨u, hu⟩, hba⟩ := not_imp.mp ha
  let d := A.parameter * u
  have hd : (d : A.ring) <ᵥ b := (mul_vlt_mul_left (nz u) small).trans_vle
    (by simpa using hu)
  have hcont : Continuous (fun z : A.ring => (z - a) * (↑d⁻¹ : A.ring)) := by fun_prop
  filter_upwards [(hcont.continuousAt (x := a)).preimage_mem_nhds
    (A.plus_open.mem_nhds (by simp))] with z hz
  have hle : z - a ≤ᵥ (d : A.ring) := by
    simpa [mul_assoc] using mul_vle_mul_left (bounded _ hz) (d : A.ring)
  intro h
  have hb := h ⟨u, hu⟩
  rcases vle_add_cases (z - a) a with h' | h' <;> rw [sub_add_cancel] at h'
  · exact hd (hb.trans (h'.trans hle))
  · exact hba (hb.trans h')

private theorem realizes_map (g : TateRingMap p A B) {f : α → B.Space} {x : B.Space}
    (h : Realizes l f x) : Realizes l (g.spa p ∘ f) (g.spa p x) := by
  intro a b
  change x.1.relation.vle (g.hom a) (g.hom b) ↔
    (∃ u : A.ringˣ, ∀ᶠ i in (l : Filter α), (f i).1.relation.vle (g.hom u) (g.hom a)) →
    ∀ᶠ i in (l : Filter α), (f i).1.relation.vle (g.hom a) (g.hom b)
  rw [h]
  constructor
  · rintro e ⟨u, hu⟩
    exact e ⟨Units.map g.hom.toMonoidHom u, hu⟩
  rintro e ⟨u, hu⟩
  have ht := ((g.continuous.tendsto 0).comp A.parameter_nilpotent).mul_const (↑u⁻¹ : B.ring)
  rw [map_zero, zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (B.plus_open.mem_nhds B.plus.zero_mem)).exists
  refine e ⟨A.parameter ^ n, hu.mono fun i hi => ?_⟩
  let w := (f i).1.relation
  have he := mul_vle_mul_left ((f i).2.2 _ hn) (u : B.ring)
  exact vle_trans (by simpa [Function.comp_apply, mul_assoc] using he) hi

-- The most general limit in a chart depends only on its range, not the chart.
private def Generic {Y : Type} [TopologicalSpace Y] (f : α → Y) (K : Set Y) (x : Y) : Prop :=
  x ∈ K ∧ Tendsto f l (𝓝 x) ∧ ∀ y ∈ K, Tendsto f l (𝓝 y) →
    𝓝 x ≤ 𝓝 y ∧ (𝓝 y ≤ 𝓝 x → x = y)

private theorem generic_of_realizes {Y : Type} [TopologicalSpace Y] (e : A.Space → Y)
    (he : IsOpenEmbedding e) {f : α → A.Space} {x : A.Space} (h : Realizes l f x) :
    Generic l (e ∘ f) (Set.range e) (e x) := by
  let basic (a b : A.ring) : Set A.Space := Subtype.val ⁻¹' basicOpen a b
  have test (y : A.Space) (L : Filter A.Space) : L ≤ 𝓝 y ↔
      ∀ a b, y ∈ basic a b → basic a b ∈ L := by
    rw [nhds_subtype_eq_comap, ← map_le_iff_le_comap]
    change _ ≤ @nhds _ (TopologicalSpace.generateFrom _) _ ↔ _
    rw [TopologicalSpace.nhds_generateFrom]
    constructor
    · intro hl a b hy
      change basicOpen a b ∈ Filter.map Subtype.val L
      exact le_principal_iff.mp (hl.trans (iInf₂_le (basicOpen a b) ⟨hy, a, b, rfl⟩))
    · intro hl
      refine le_iInf₂ fun s hs => ?_
      obtain ⟨hy, a, b, rfl⟩ := hs
      exact le_principal_iff.mpr (hl a b hy)
  have opn (a b : A.ring) (y : A.Space) (hy : y ∈ basic a b) : basic a b ∈ 𝓝 y :=
    (test y _).mp le_rfl a b hy
  have conv : Tendsto f l (𝓝 x) := by
    apply (test x _).mpr
    rintro a b ⟨ha, hb⟩
    rw [h] at hb
    obtain ⟨⟨u, hu⟩, hz⟩ := not_imp.mp hb
    have hab : ∀ᶠ i in (l : Filter α), (f i).1.relation.vle a b := by
      by_contra hn
      exact hn ((h _ _).mp ha ⟨u, (hu.and (Ultrafilter.eventually_not.mpr hn)).mono
        fun i hi => (f i).1.relation.vle_trans hi.1
          (((f i).1.relation.vle_total b a).resolve_right hi.2)⟩)
    exact (hab.and (Ultrafilter.eventually_not.mpr hz)).mono fun _ hi => hi
  refine ⟨⟨x, rfl⟩, he.tendsto_nhds_iff.mp conv, ?_⟩
  rintro _ ⟨y, rfl⟩ hy
  have ty := he.tendsto_nhds_iff.mpr hy
  have spec : 𝓝 x ≤ 𝓝 y := by
    apply (test y _).mpr
    rintro a b ⟨ha, hb⟩
    apply opn
    have ev := ty.eventually (opn a b y ⟨ha, hb⟩)
    refine ⟨(h a b).mpr fun _ => ev.mono fun _ hi => hi.1, ?_⟩
    obtain ⟨n, hn⟩ := (A.parameter_nilpotent.eventually ((y.2.1 b).mem_nhds hb)).exists
    let w := y.1.relation
    have eu := ty.eventually (opn _ b y ⟨vlt.vle hn, hb⟩)
    intro h0
    exact (Ultrafilter.eventually_not.mp (ev.mono fun _ hi => hi.2))
      ((h b 0).mp h0 ⟨A.parameter ^ n, eu.mono fun _ hi => hi.1⟩)
  refine ⟨by rw [← he.map_nhds_eq x, ← he.map_nhds_eq y]; exact map_mono spec, fun back => ?_⟩
  have rev : 𝓝 y ≤ 𝓝 x := by
    rw [he.toIsInducing.nhds_eq_comap y, he.toIsInducing.nhds_eq_comap x]
    exact comap_mono back
  have cmp (u v : A.Space) (huv : 𝓝 u ≤ 𝓝 v) (hvu : 𝓝 v ≤ 𝓝 u) (a b : A.ring)
      (hab : u.1.relation.vle a b) : v.1.relation.vle a b := by
    by_cases hz : u.1.relation.vle b 0
    · have h0 : v.1.relation.vle a 0 := by
        by_contra hn
        have e : u ∈ basic a a := mem_of_mem_nhds (huv (opn a a v
          ⟨(v.1.relation.vle_total a a).elim id id, hn⟩))
        exact e.2 (u.1.relation.vle_trans hab hz)
      exact v.1.relation.vle_trans h0 (@zero_vle _ _ v.1.relation b)
    exact (show v ∈ basic a b from mem_of_mem_nhds (hvu (opn a b u ⟨hab, hz⟩))).1
  apply congrArg e
  apply Subtype.ext
  apply Spectrum.ext
  apply ValuativeRel.ext
  funext a b
  exact propext ⟨cmp x y spec rev a b, cmp y x rev spec a b⟩

private def chartMap {Y : AnalyticAdicSpace p} (U : Chart p Y) : U.pair.Space → Y.obj.space :=
  U.map.val.base ∘ U.model.point.symm

private theorem chart_limit {Y : AnalyticAdicSpace p} (U : Chart p Y)
    (f : α → Y.obj.space) (hf : ∀ a, f a ∈ Set.range U.map.val.base) :
    ∃ x, Generic l f (Set.range U.map.val.base) x ∧
      ∀ {Z : AnalyticAdicSpace p} (g : Y ⟶ Z) (V : Chart p Z) (m : AffinoidMap p U V),
        U.map ≫ g.hom = m.valued ≫ V.map →
        Generic l (g.hom.val.base ∘ f) (Set.range V.map.val.base) (g.hom.val.base x) := by
  have gen {W : AnalyticAdicSpace p} (T : Chart p W) {a : α → T.pair.Space} {y : T.pair.Space}
      (h : Realizes l a y) :
      Generic l (chartMap T ∘ a) (Set.range T.map.val.base) (chartMap T y) := by
    have e : IsOpenEmbedding (chartMap T) :=
      T.open_embedding.comp T.model.point.symm.isOpenEmbedding
    have r : Set.range (chartMap T) = Set.range T.map.val.base :=
      by simp [chartMap, Set.range_comp]
    rw [← r]
    exact generic_of_realizes l _ e h
  choose a ha using hf
  let t := U.model.point ∘ a
  have ht : f = chartMap U ∘ t := by
    funext i
    simp [chartMap, t, ha]
  obtain ⟨x, hx⟩ := realizes_exists l t
  rw [ht]
  refine ⟨chartMap U x, gen U hx, ?_⟩
  intro Z g V m sq
  have eq : g.hom.val.base ∘ chartMap U = chartMap V ∘ m.ring.spa p := by
    funext y
    have e := congrArg (fun k : U.model.valued ⟶ Z.obj => k.val.base (U.model.point.symm y)) sq
    change g.hom.val.base (U.map.val.base _) = V.map.val.base (m.valued.val.base _) at e
    refine e.trans (congrArg V.map.val.base ?_)
    exact V.model.point.injective (by rw [m.points, V.model.point.apply_symm_apply,
      U.model.point.apply_symm_apply])
  change Generic l ((g.hom.val.base ∘ chartMap U) ∘ t) _ ((g.hom.val.base ∘ chartMap U) x)
  rw [eq]
  exact gen V (realizes_map l m.ring hx)

end Valuations

omit [Fact p.Prime] in
private theorem compact_chart_fiber {F : Presheaves p X} (D : ProEtalePresentation p X F)
    (i : D.ind.I) (V : Chart p (D.ind.F.obj i).unop.obj.left) :
    IsCompact ((limit.π (diagram p X D ⋙ etaleSpaces p X) (op i)) ⁻¹'
      Set.range V.map.val.base) := by
  let E := diagram p X D
  let T := E ⋙ etaleSpaces p X
  let H := Over.forget (op i)
  let c := (limit.cone T).whisker H
  let hc : IsLimit c := (Functor.Initial.isLimitWhiskerEquiv H _).symm (limit.isLimit T)
  let K := (limit.π T (op i)) ⁻¹' Set.range V.map.val.base
  change IsCompact K
  rw [isCompact_iff_compactSpace]
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro l _
  let Y (j : Over (op i)) := (E.obj j.left).obj.left
  let π (j : Over (op i)) : K → (Y j).obj.space := fun z => c.π.app j z.val
  have fin {j k : D.ind.Iᵒᵖ} (u : j ⟶ k) : IsAnalyticFiniteEtale p (E.map u).hom.left :=
    D.finite_etale u.unop
  have ex (j : Over (op i)) : ∃ U : Chart p (Y j), Set.range U.map.val.base =
      (T.map j.hom) ⁻¹' Set.range V.map.val.base := by
    obtain ⟨U, _, _, _, e⟩ := fin j.hom V
    exact ⟨U, e⟩
  choose U hU using ex
  have inside (j : Over (op i)) (z : K) : π j z ∈ Set.range (U j).map.val.base := by
    rw [hU]
    change T.map j.hom (limit.π T j.left z.val) ∈ Set.range V.map.val.base
    rw [← ConcreteCategory.comp_apply, limit.w]
    exact z.property
  have existsPoint (j : Over (op i)) : ∃ x, Generic l (π j) (Set.range (U j).map.val.base) x := by
    obtain ⟨x, h, _⟩ := chart_limit l (U j) (π j) (inside j)
    exact ⟨x, h⟩
  choose x hx using existsPoint
  have uniq {W : Type} [TopologicalSpace W] {f : K → W} {s : Set W} {a b : W}
      (ha : Generic l f s a) (hb : Generic l f s b) : a = b :=
    (ha.2.2 b hb.1 hb.2.1).2 (hb.2.2 a ha.1 ha.2.1).1
  have compat {j k : Over (op i)} (u : j ⟶ k) : T.map u.left (x j) = x k := by
    obtain ⟨W, m, sq, _, hW⟩ := fin u.left (U k)
    have hr : Set.range W.map.val.base = Set.range (U j).map.val.base := by
      rw [hW, hU, hU]
      change (T.map u.left) ⁻¹' ((T.map k.hom) ⁻¹' _) = _
      rw [← Set.preimage_comp, ← ConcreteCategory.coe_comp, ← T.map_comp, Over.w]
    obtain ⟨y, hy, hg⟩ := chart_limit l W (π j) (by rw [hr]; exact inside j)
    rw [hr] at hy
    rw [← uniq hy (hx j)]
    apply uniq _ (hx k)
    have he : π k = T.map u.left ∘ π j := by
      funext z
      change limit.π T k.left z.val = T.map u.left (limit.π T j.left z.val)
      rw [← ConcreteCategory.comp_apply, limit.w]
    rw [he]
    exact hg _ _ m sq
  let hct := isLimitOfPreserves (_root_.CategoryTheory.forget TopCat) hc
  let s : ((H ⋙ T) ⋙ _root_.CategoryTheory.forget TopCat).sections :=
    ⟨x, fun u => compat u⟩
  let y : c.pt := (Types.isLimitEquivSections hct).symm s
  have hy (j : Over (op i)) : c.π.app j y = x j :=
    Types.isLimitEquivSections_symm_apply hct s j
  have hyK : y ∈ K := by
    let j := Over.mk (𝟙 (op i))
    have hm := (hx j).1
    rw [hU, ← hy] at hm
    change T.map j.hom (limit.π T j.left y) ∈ Set.range V.map.val.base at hm
    rw [← ConcreteCategory.comp_apply, limit.w] at hm
    exact hm
  refine ⟨⟨y, hyK⟩, Set.mem_univ _, ?_⟩
  change Tendsto id (l : Filter K) (𝓝 (⟨y, hyK⟩ : K))
  rw [tendsto_subtype_rng]
  change Filter.map (Subtype.val : K → c.pt) (l : Filter K) ≤ @nhds _ c.pt.str y
  rw [TopCat.induced_of_isLimit c hc, nhds_iInf]
  refine le_iInf fun j => ?_
  rw [nhds_induced, hy, ← map_le_iff_le_comap, Filter.map_map]
  exact (hx j).2.1

omit [Fact p.Prime] in
private theorem etale_chart_arrow (T : AnalyticProObjectSites.Etale p X)
    (t : T.obj.left.obj.space) :
    ∃ (V : Chart p T.obj.left) (U : AnalyticProObjectSites.Etale p X) (f : U ⟶ T),
      IsAnalyticEtale p f.hom.left ∧ t ∈ Set.range V.map.val.base ∧
      Set.range f.hom.left.hom.val.base = Set.range V.map.val.base := by
  classical
  obtain ⟨c⟩ := T.property t
  let V := c.source
  let A := V.pair
  let Y := AnalyticAdicDiamondification.affineObject p V.model
  let W : Chart p Y := {
    pair := A
    model := V.model
    map := 𝟙 _
    open_embedding := IsOpenEmbedding.id
    stalk_iso x := by
      change IsIso ((𝟙 _ : V.model.valued.space ⟶ V.model.valued.space).stalkMap x)
      rw [AlgebraicGeometry.LocallyRingedSpace.stalkMap_id]
      exact ⟨⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩⟩
    sections U _ := @IsHomeomorph.id _ (V.model.valued.sectionTopology U) }
  let g : Y ⟶ T.obj.left := ObjectProperty.homMk V.map
  have hgt : IsAnalyticEtale p (g ≫ T.obj.hom) := by
    intro y
    let m : AffinoidMap p W c.target :=
      ⟨c.map.ring, c.map.valued, c.map.points, c.map.coordinates⟩
    refine ⟨⟨W, c.target, ⟨y, rfl⟩, m, ?_, c.etale⟩⟩
    change 𝟙 V.model.valued ≫ V.map ≫ T.obj.hom.hom = c.map.valued ≫ c.target.map
    exact (Category.id_comp _).trans c.square
  let U : AnalyticProObjectSites.Etale p X := ⟨Over.mk (g ≫ T.obj.hom), hgt⟩
  let f : U ⟶ T := ObjectProperty.homMk (Over.homMk g rfl)
  refine ⟨V, U, f, ?_, c.point, rfl⟩
  let r : TateRingMap p A A := ⟨RingHom.id _, continuous_id, fun _ h => h⟩
  let m : AffinoidMap p W V := ⟨r, 𝟙 _, fun _ => rfl, fun _ => rfl⟩
  let D : RationalTateModel p A := {
    numerators := {1}
    denominator := 1
    open_ideal := by simp
    pair := A
    map := r
    fraction := ⟨1, rfl, by simp [r]⟩
    universal Q u _ := by
      refine ⟨u, rfl, ?_⟩
      rintro ⟨v, hv, hv'⟩ e
      cases u with
      | mk u hu hu' =>
        change v = u at e
        subst v
        rfl
    domain := ⊤
    mem_domain x := by
      have hn := x.1.relation.not_vle_one_zero
      simp [hn]
    point := (Homeomorph.Set.univ _).symm
    point_normalized _ := rfl }
  intro y
  refine ⟨⟨W, V, ⟨y, rfl⟩, m, rfl, A, r, D, RingEquiv.refl _, ?_,
    continuous_id, continuous_id, fun _ => Iff.rfl, rfl⟩⟩
  change Module.Finite A.ring A.ring ∧ Algebra.Etale A.ring A.ring ∧
    ∀ s, s ∈ A.plus ↔ A.plus.subtype.IsIntegralElem s
  refine ⟨Module.Finite.self _, inferInstance, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · exact A.plus.subtype.isIntegralElem_map (x := ⟨s, hs⟩)
  · have := A.plus_integral
    obtain ⟨z, rfl⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := A.plus) (A := A.ring)).mp hs
    exact z.property

omit [Fact p.Prime] in
private theorem bms_embedding {U T : AnalyticProObjectSites.Etale p X} (f : U ⟶ T)
    (hf : IsAnalyticEtale p f.hom.left) : IsBMSCoverMap p X P ((etaleEmbedding p X).map f) := by
  let g := (etaleEmbedding p X).map f
  let B := (etaleEmbedding p X).obj T
  have empty (i : Fin 1) (j : Set.Iio i) : False :=
    (ne_of_lt (show j.val < i from j.property)) (Subsingleton.elim _ _)
  have et : IsEtaleMap p X g := by
    refine ⟨U, T, f, 𝟙 _, 𝟙 _, hf, ?_⟩
    exact IsPullback.of_id_fst
  refine ⟨{
    index := Fin 1
    diagram := (Functor.const (Fin 1)ᵒᵖ).obj (Over.mk g)
    first_etale := et
    previous := fun _ => Over.mk (𝟙 B)
    previousCone := fun i => {
      pt := Over.mk (𝟙 B)
      π := { app := fun j => (empty i j.unop).elim
             naturality := fun {j} _ _ => (empty i j.unop).elim } }
    previous_point := fun _ => rfl
    previous_isLimit := fun i => {
      lift := fun c => Over.mkIdTerminal.from c.pt
      fac := fun _ j => (empty i j.unop).elim
      uniq := fun _ _ _ => Over.mkIdTerminal.hom_ext _ _ }
    step := fun _ => Over.mkIdTerminal.from (Over.mk g)
    step_triangle := fun i j => (empty i j).elim
    step_finite_etale := fun _ h => (h (Subsingleton.elim _ _)).elim
    step_surjective := fun _ h => (h (Subsingleton.elim _ _)).elim
    cone := constCone _ (Over.mk g)
    point := rfl
    isLimit := isLimitConstCone _ _ }⟩

set_option backward.isDefEq.respectTransparency false in
omit [Fact p.Prime] in
private theorem bounded_cover (U : ProEtaleSite p X) (S : Sieve U)
    (h : ∀ (V : ProEtaleSite p X) (f : V ⟶ U),
      (∃ K : Set (P.functor.obj U), IsCompact K ∧ Set.range (P.functor.map f) ⊆ K) → S f) :
    S ∈ proTopology p X P U := by
  let D : ProEtalePresentation p X U.unop.obj := Classical.choice U.unop.property
  let i : D.ind.I := Classical.choice D.ind.hI.nonempty
  let T := (D.ind.F.obj i).unop
  let E := etaleEmbedding p X
  let ρ (Y : AnalyticProObjectSites.Etale p X) : P.functor.obj (E.obj Y) ≅
      (etaleSpaces p X).obj Y := P.restriction.app _ ≪≫ P.original.app Y
  have nat {A B : AnalyticProObjectSites.Etale p X} (g : A ⟶ B) :
      P.functor.map (E.map g) ≫ (ρ B).hom = (ρ A).hom ≫ (etaleSpaces p X).map g := by
    change _ ≫ P.restriction.hom.app (E.obj B) ≫ P.original.hom.app B =
      (P.restriction.hom.app (E.obj A) ≫ P.original.hom.app A) ≫ _
    rw [← Category.assoc, P.restriction.hom.naturality, Category.assoc, Category.assoc,
      ← P.original.hom.naturality]
    rfl
  let δ : U ⟶ E.obj T := (ObjectProperty.homMk (D.ind.ι.app i)).op
  have norm : P.functor.map δ ≫ (ρ T).hom =
      (P.iso D).hom ≫ limit.π (diagram p X D ⋙ etaleSpaces p X) (op i) := by
    change _ ≫ P.restriction.hom.app (E.obj T) ≫ P.original.hom.app T = _
    rw [← Category.assoc, P.restriction.hom.naturality, Category.assoc]
    exact P.normalized D i
  choose V W f hf ht hr using etale_chart_arrow p X T
  let I := ULift.{1} T.obj.left.obj.space
  let Y (t : I) := E.obj (W t.down)
  let g (t : I) : Y t ⟶ E.obj T := E.map (f t.down)
  have cov : Sieve.ofArrows Y g ∈ proTopology p X P (E.obj T) := by
    apply (GrothendieckTopology.mem_sInf _ _).mpr
    intro J hJ
    apply hJ I _ Y g (fun t => bms_embedding p X P _ (hf t.down))
    intro x
    let t : I := ULift.up ((ρ T).hom x)
    have hm : t.down ∈ Set.range (f t.down).hom.left.hom.val.base := by
      rw [hr]; exact ht _
    obtain ⟨z, hz⟩ := hm
    refine ⟨t, (ρ (W t.down)).inv z, ?_⟩
    apply (TopCat.homeoOfIso (ρ T)).injective
    change (ρ T).hom (P.functor.map (E.map _) ((ρ _).inv z)) = (ρ T).hom x
    rw [← ConcreteCategory.comp_apply, nat, ← ConcreteCategory.comp_apply,
      Iso.inv_hom_id_assoc]
    exact hz
  apply (proTopology p X P).superset_covering _
    ((proTopology p X P).pullback_stable δ cov)
  intro Z a ha
  obtain ⟨t, b, e⟩ := (Sieve.mem_ofArrows_iff Y g (a ≫ δ)).mp ha
  let K := (limit.π (diagram p X D ⋙ etaleSpaces p X) (op i)) ⁻¹'
    Set.range (V t.down).map.val.base
  apply h Z a
  refine ⟨(TopCat.homeoOfIso (P.iso D)) ⁻¹' K,
    (TopCat.homeoOfIso (P.iso D)).isCompact_preimage.mpr
      (compact_chart_fiber p X D i (V t.down)), ?_⟩
  rintro _ ⟨z, rfl⟩
  change limit.π (diagram p X D ⋙ etaleSpaces p X) (op i)
    ((P.iso D).hom (P.functor.map a z)) ∈ Set.range (V t.down).map.val.base
  have eq : P.functor.map a ≫ (P.iso D).hom ≫
      limit.π (diagram p X D ⋙ etaleSpaces p X) (op i) =
      P.functor.map b ≫ (ρ (W t.down)).hom ≫ (etaleSpaces p X).map (f t.down) := by
    rw [← norm, ← Category.assoc, ← P.functor.map_comp, e, P.functor.map_comp,
      Category.assoc, ← nat]
  rw [← hr]
  refine ⟨(ρ (W t.down)).hom (P.functor.map b z), ?_⟩
  exact congrArg (fun k : P.functor.obj Z ⟶ (etaleSpaces p X).obj T => k z) eq.symm

private abbrev scalars (p : ℕ) := CommRingCat.of (ULift.{1} (IntegerPInversion p))

private abbrev scalarPresheaf := (Functor.const (ProEtaleSite p X)ᵒᵖ).obj (scalars p)

private def scalarHom {A : CommRingCat.{1}} (h : IsUnit (p : A)) : scalars p ⟶ A :=
  CommRingCat.ofHom ((IsLocalization.Away.lift (p : ℤ) (S := IntegerPInversion p)
    (g := Int.castRingHom A) (by simpa using h)).comp ULift.ringEquiv.toRingHom)

private theorem scalar_ext (p : ℕ) {A : CommRingCat.{1}} (f g : scalars p ⟶ A) : f = g := by
  let u : IntegerPInversion p →+* ULift.{1} (IntegerPInversion p) := ULift.ringEquiv.symm.toRingHom
  have h : f.hom.comp u = g.hom.comp u :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ)) (RingHom.ext_int _ _)
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => DFunLike.congr_fun h x.down

private def rationalScalar : scalarPresheaf p X ⟶ rawRational p X P where
  app U := scalarHom p (by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
    let g : ℚ_[p] →+* ULift.{1} C(P.functor.obj U.unop, ℚ_[p]) :=
      ULift.ringEquiv.symm.toRingHom.comp ContinuousMap.C
    change IsUnit (p : ULift.{1} C(P.functor.obj U.unop, ℚ_[p]))
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hp).map g)
  naturality {_ _} _ := scalar_ext p _ _

private def comparison : rawIntegral p X P ⨿ scalarPresheaf p X ⟶ rawRational p X P :=
  coprod.desc (integralRationalRaw p X P) (rationalScalar p X P)

private theorem fractions (p : ℕ) {R B : CommRingCat.{1}} (i : R ⟶ B) (j : scalars p ⟶ B)
    (h : IsColimit (BinaryCofan.mk i j)) :
    IsUnit (p : B) ∧ ∀ b : B, ∃ (n : ℕ) (a : R), b * (p : B) ^ n = i.hom a := by
  have hp : IsUnit (p : B) := by
    let r : IntegerPInversion p →+* B := j.hom.comp ULift.ringEquiv.symm.toRingHom
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := IntegerPInversion p) (p : ℤ)).map r
  refine ⟨hp, fun b => ?_⟩
  let A := Localization.Away (p : R)
  let g : R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  let k : scalars p ⟶ CommRingCat.of A := scalarHom p (by
    change IsUnit (p : A)
    simpa using IsLocalization.Away.algebraMap_isUnit (S := A) (p : R))
  let l : CommRingCat.of A ⟶ B := CommRingCat.ofHom
    (IsLocalization.Away.lift (p : R) (g := i.hom) (by rwa [map_natCast]))
  let d : B ⟶ CommRingCat.of A := BinaryCofan.IsColimit.desc h g k
  have hl : g ≫ l = i := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => IsLocalization.Away.lift_eq (p : R) (g := i.hom)
      (by rwa [map_natCast]) a
  have hd : d ≫ l = 𝟙 B := by
    apply BinaryCofan.IsColimit.hom_ext h
    · exact (BinaryCofan.IsColimit.inl_desc_assoc h g k l).trans
        (hl.trans (Category.comp_id i).symm)
    · exact scalar_ext p _ _
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (p : R) (d.hom b : A)
  refine ⟨n, a, ?_⟩
  change d.hom b * (g.hom p) ^ n = g.hom a at e
  have em := congrArg l.hom e
  rw [map_mul, map_pow, ← RingHom.comp_apply, ← CommRingCat.hom_comp, hd,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, hl, map_natCast,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, hl] at em
  exact em

private theorem comparison_local : (proTopology p X P).W (comparison p X P) := by
  let A := rawIntegral p X P
  let C := scalarPresheaf p X
  let B := A ⨿ C
  let i : A ⟶ B := coprod.inl
  let j : C ⟶ B := coprod.inr
  let q := comparison p X P
  have hi (V) : (i.app V ≫ q.app V) = (integralRationalRaw p X P).app V :=
    NatTrans.congr_app (coprod.inl_desc (integralRationalRaw p X P) (rationalScalar p X P)) V
  have hf (V) := fractions p (i.app V) (j.app V)
    (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ _).obj V) i j
      (isColimitOfPreserves _ (coprodIsCoprod A C)))
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · apply Presheaf.isLocallyInjective_of_injective
    intro V
    change Function.Injective (q.app V).hom
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨n, a, ha⟩ := (hf V).2 b
    have he : ((integralRationalRaw p X P).app V).hom a = 0 := by
      rw [← hi V, CommRingCat.hom_comp, RingHom.comp_apply, ← ha, map_mul, hb, zero_mul]
    have haz : a = 0 := by
      apply ULift.ext
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun y : ULift.{1} C(P.functor.obj V.unop, ℚ_[p]) => y.down x) he
    apply ((hf V).1.pow n).mul_right_cancel
    rw [ha, haz, map_zero, zero_mul]
  · constructor
    intro U s
    apply bounded_cover p X P U
    rintro V f ⟨K, hK, hsub⟩
    let a : C(P.functor.obj U, ℚ_[p]) := s.down
    obtain ⟨M, hM⟩ := hK.bddAbove_image a.continuous.norm.continuousOn
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p_lt_one (p := p))).const_mul M
    rw [mul_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    let t : C(P.functor.obj V, ℚ_[p]) := a.comp (P.functor.map f).hom * (p : C(_, ℚ_[p])) ^ n
    have ht' (x) : ‖t x‖ ≤ 1 := by
      simp only [t, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.natCast_apply,
        ContinuousMap.comp_apply, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (hM ⟨_, hsub ⟨x, rfl⟩, rfl⟩)
        (pow_nonneg (norm_nonneg _) n)).trans hn.le
    let z : (A.obj (op V)) := ULift.up (show C(P.functor.obj V, ℤ_[p]) from
      ⟨fun x => ⟨t x, ht' x⟩, t.continuous.subtype_mk ht'⟩)
    obtain ⟨w, hw⟩ := ((hf (op V)).1.pow n).exists_left_inv
    refine ⟨(i.app (op V)).hom z * w, ?_⟩
    change (q.app (op V)).hom _ = ((rawRational p X P).map f.op).hom s
    apply ((((hf (op V)).1.pow n).map (q.app (op V)).hom)).mul_right_cancel
    rw [← map_mul, mul_assoc, hw, mul_one, ← RingHom.comp_apply, ← CommRingCat.hom_comp, hi,
      map_pow, map_natCast]
    rfl

variable [HasSheafify (proTopology p X P) CommRingCat.{1}]

set_option linter.unusedVariables false in
/-- Full Qhat is the sheafified p-inversion; no global lattice is a parameter. -/
@[nolint unusedArguments] public def rationalInversionSource
    (hNoeth : AnalyticProObjectSites.IsLocallyNoetherian p X) : RationalInversionSource p X P := by
  let L := presheafToSheaf (proTopology p X P) CommRingCat.{1}
  have : IsIso (L.map (comparison p X P)) :=
    ((proTopology p X P).W_iff _).mp (comparison_local p X P)
  let e := @asIso _ _ _ _ (L.map (comparison p X P)) this
  refine ⟨PreservesColimitPair.iso L (rawIntegral p X P) (scalarPresheaf p X) ≪≫ e, ?_⟩
  change coprod.inl ≫ coprodComparison L (rawIntegral p X P) (scalarPresheaf p X) ≫
    L.map (comparison p X P) = L.map (integralRationalRaw p X P)
  rw [coprodComparison, coprod.inl_desc_assoc, ← Functor.map_comp, comparison, coprod.inl_desc]

end WantedExt.AlgebraicGeometry.AnalyticPeriodSources
