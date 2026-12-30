/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.SoftComplex
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.UnitInterval

/-!
# Direct image with proper supports along a complex line

Let `Γ` be a soft complex on `B × ℂ` whose stalk cohomology vanishes in degrees greater than `c`,
and let `r i` be finitely many functions on a subset `S` of `B`, continuous at a point `b₀` of `S`
and with distinct values there. If the stalk cohomology is locally constant along the graphs of
the `r i` at `b₀` and along their complement over the points of `S` near `b₀`, then the stalk
cohomology of the direct image of `Γ` with proper supports on `B` is locally constant along `S` near
`b₀`, and vanishes at `b₀` in degrees greater than `c + 2`
(`SoftComplex.locConst_map_fst_complex`).
-/

open Filter Topology Set

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

namespace SoftComplex

variable {k : Type} [Field k] {E : Type} [TopologicalSpace E] [T2Space E] (Γ : SoftComplex k E)

/- Gluing two primitives which agree near the intersection of two closed sets. -/
private theorem exists_glue {i j : ℤ} {C C' : Set E} (hC : IsClosed C) (hC' : IsClosed C')
    (s : Γ.X j) (u u' : Γ.X i) (hu : s - Γ.d i j u ∈ Γ.van j C) (hu' : s - Γ.d i j u' ∈ Γ.van j C')
    (h : u - u' ∈ Γ.van i (C ∩ C')) :
    ∃ w, s - Γ.d i j w ∈ Γ.van j (C ∪ C') ∧ u - w ∈ Γ.van i C ∧ u' - w ∈ Γ.van i C' := by
  rw [Γ.van_inter i hC hC'] at h
  obtain ⟨a, ha, a', ha', haa'⟩ := Submodule.mem_sup.mp h
  have hw : u - a = u' + a' := by
    rw [← sub_add_cancel u u', ← haa']
    abel
  refine ⟨u - a, ?_, by rwa [sub_sub_cancel], ?_⟩
  · rw [Γ.van_union]
    constructor
    · rw [map_sub, ← sub_add]
      exact add_mem hu (Γ.d_mem_van ha)
    · rw [hw, map_add, ← sub_sub]
      exact sub_mem hu' (Γ.d_mem_van ha')
  · rw [hw, sub_add_cancel_left]
    exact neg_mem ha'

variable {γ : ℝ → E} (hγ : IsClosedEmbedding γ) {S : Set E}

include hγ in
/- A primitive near one end of an interval extends along the interval, if the stalk cohomology
is locally constant along the rest of the interval. -/
private theorem exists_primitive_Icc {x y : ℝ} (hxy : x ≤ y) (hS : ∀ t ∈ Ioc x y, γ t ∈ S)
    (hl : ∀ t ∈ Ioc x y, Γ.LocConst S (γ t)) {i j : ℤ} (hij : i + 1 = j) (s : Γ.X j)
    (u₀ : Γ.X i) (h₀ : s - Γ.d i j u₀ ∈ Γ.van j {γ x})
    (hs : Γ.d j (j + 1) s ∈ Γ.van (j + 1) (γ '' Icc x y)) :
    ∃ u, s - Γ.d i j u ∈ Γ.van j (γ '' Icc x y) ∧ u - u₀ ∈ Γ.van i {γ x} := by
  let T (t : ℝ) : Prop := ∃ u, s - Γ.d i j u ∈ Γ.van j (γ '' Icc x t) ∧ u - u₀ ∈ Γ.van i {γ x}
  have hcl (a b : ℝ) : IsClosed (γ '' Icc a b) := hγ.isClosedMap _ isClosed_Icc
  have sub {a b t : ℝ} (ht : t ∈ Icc a b) : ({γ t} : Set E) ⊆ γ '' Icc a b :=
    singleton_subset_iff.mpr (mem_image_of_mem γ ht)
  have key (t₀ : ℝ) (ht₀ : t₀ ∈ Icc x y) : ∃ ε > 0, ∀ t₁ ∈ Icc x y, ∀ z ∈ Icc x y,
      t₁ ∈ Ioo (t₀ - ε) (t₀ + ε) → z ∈ Ioo (t₀ - ε) (t₀ + ε) → t₁ ≤ z → T t₁ → T z := by
    have cont := hγ.continuous.tendsto t₀
    rcases ht₀.1.eq_or_lt with rfl | hxt
    · have h1 : ∀ᶠ t in 𝓝 x, s - Γ.d i j u₀ ∈ Γ.van j {γ t} :=
        cont.eventually (Γ.stalks.open_V _ _ _ h₀)
      obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.mp h1
      rw [Real.ball_eq_Ioo] at h1
      refine ⟨ε, hε, fun t₁ _ z hz _ hz' _ _ ↦ ⟨u₀, ?_, by simp⟩⟩
      rw [mem_van, Set.disjoint_right]
      rintro _ ⟨t, ht, rfl⟩ hmem
      exact Set.disjoint_left.mp (h1 t ⟨by linarith [ht.1], ht.2.trans_lt hz'.2⟩) hmem rfl
    have ht₀' : t₀ ∈ Ioc x y := ⟨hxt, ht₀.2⟩
    have hl₀ := hl t₀ ht₀'
    have tend : Tendsto γ (𝓝[Ioc x y] t₀) (𝓝[S] (γ t₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cont.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono hS⟩
    have hsZ : s ∈ (Γ.stalks.sys j).Z (γ t₀) :=
      Γ.van_anti (sub ht₀) hs
    have inj := tend.eventually ((hl₀ j).coInj (k ∙ s) inferInstance
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hsZ))
    obtain ⟨E₁, hE₁, hE₁Z, surj⟩ := (hl₀ i).coSurj
    have surj := tend.eventually surj
    have hE₁' : ∀ᶠ t in 𝓝 t₀, E₁ ≤ (Γ.stalks.sys i).Z (γ t) :=
      cont.eventually (eventually_le_of_open ((Γ.stalks.sys i).open_Z _) E₁ hE₁Z)
    by_cases hsN : s ∈ (Γ.stalks.sys j).N (γ t₀)
    · obtain ⟨w, hw⟩ := (Γ.stalks.mem_N hij).mp hsN
      have hw' : ∀ᶠ t in 𝓝 t₀, s - Γ.d i j w ∈ Γ.van j {γ t} :=
        cont.eventually (Γ.stalks.open_V _ _ _ hw)
      have hx' : ∀ᶠ t in 𝓝 t₀, x < t := lt_mem_nhds hxt
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp
        ((eventually_nhdsWithin_iff.mp surj).and (hE₁'.and (hw'.and hx')))
      rw [Real.ball_eq_Ioo] at h
      refine ⟨ε, hε, fun t₁ ht₁ z hz ht₁' hz' hle ⟨u, hu, hu₀⟩ ↦ ?_⟩
      obtain ⟨hsurj, -, hw₁, hxt₁⟩ := h t₁ ht₁'
      have hu₁ : s - Γ.d i j u ∈ Γ.van j {γ t₁} :=
        Γ.van_anti (sub ⟨ht₁.1, le_rfl⟩) hu
      have hd : u - w ∈ (Γ.stalks.sys i).Z (γ t₁) := by
        rw [Γ.stalks.mem_Z hij]
        have := sub_mem hw₁ hu₁
        rw [sub_sub_sub_cancel_left] at this
        rw [map_sub]
        exact this
      obtain ⟨e, he, n, hn, hen⟩ := Submodule.mem_sup.mp (hsurj ⟨hxt₁, ht₁.2⟩ hd)
      obtain ⟨m, hm⟩ := (Γ.stalks.mem_N (sub_add_cancel i 1)).mp hn
      have hmid (t : ℝ) (ht : t ∈ Icc t₁ z) : t ∈ Ioo (t₀ - ε) (t₀ + ε) :=
        ⟨ht₁'.1.trans_le ht.1, ht.2.trans_lt hz'.2⟩
      have h2 : s - Γ.d i j (w + e + Γ.d (i - 1) i m) ∈ Γ.van j (γ '' Icc t₁ z) := by
        rw [mem_van, Set.disjoint_right]
        rintro _ ⟨t, ht, rfl⟩ hmem
        obtain ⟨-, hZ, hwt, -⟩ := h t (hmid t ht)
        have hdt : Γ.d i j e ∈ Γ.van j {γ t} := (Γ.stalks.mem_Z hij).mp (hZ he)
        have h3 := sub_mem hwt hdt
        rw [map_add, map_add, Γ.d_comp_d, add_zero, ← sub_sub] at hmem
        exact Set.disjoint_left.mp h3 hmem rfl
      have h3 : u - (w + e + Γ.d (i - 1) i m) ∈ Γ.van i (γ '' Icc x t₁ ∩ γ '' Icc t₁ z) := by
        rw [← image_inter hγ.injective, Icc_inter_Icc_eq_singleton ht₁.1 hle, image_singleton]
        have : u - (w + e + Γ.d (i - 1) i m) = n - Γ.d (i - 1) i m := by
          rw [← sub_sub, ← sub_sub, ← hen, add_sub_cancel_left]
        rw [this]
        exact hm
      obtain ⟨w', hw'1, hw'2, -⟩ := Γ.exists_glue (hcl _ _) (hcl _ _) s u _ hu h2 h3
      rw [← image_union, Icc_union_Icc_eq_Icc ht₁.1 hle] at hw'1
      refine ⟨w', hw'1, ?_⟩
      have h4 : u - w' ∈ Γ.van i {γ x} :=
        Γ.van_anti (sub ⟨le_rfl, ht₁.1⟩) hw'2
      have := sub_mem hu₀ h4
      rwa [sub_sub_sub_cancel_left] at this
    · have hx' : ∀ᶠ t in 𝓝 t₀, x < t := lt_mem_nhds hxt
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp
        ((eventually_nhdsWithin_iff.mp inj).and hx')
      rw [Real.ball_eq_Ioo] at h
      refine ⟨ε, hε, fun t₁ ht₁ z hz ht₁' hz' hle ⟨u, hu, hu₀⟩ ↦ absurd ?_ hsN⟩
      obtain ⟨hinj, hxt₁⟩ := h t₁ ht₁'
      exact hinj ⟨hxt₁, ht₁.2⟩ ⟨Submodule.mem_span_singleton_self s, (Γ.stalks.mem_N hij).mpr
        ⟨u, Γ.van_anti (sub ⟨ht₁.1, le_rfl⟩) hu⟩⟩
  choose! ε hε key using key
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hxy
    (c := fun t₀ : Icc x y ↦ Subtype.val ⁻¹' Ioo (t₀.1 - ε t₀) (t₀.1 + ε t₀))
    (fun t₀ ↦ isOpen_Ioo.preimage continuous_subtype_val)
    (fun t₀ _ ↦ mem_iUnion.mpr ⟨t₀, by
      have := hε t₀ t₀.2
      exact ⟨by linarith, by linarith⟩⟩)
  have hT (n : ℕ) : T (t n) := by
    induction n with
    | zero =>
      rw [ht0]
      exact ⟨u₀, by simpa using h₀, by simp⟩
    | succ n ih =>
      obtain ⟨t₀, ht₀⟩ := ht n
      exact key t₀ t₀.2 _ (t n).2 _ (t (n + 1)).2 (ht₀ ⟨le_rfl, hmono n.le_succ⟩)
        (ht₀ ⟨hmono n.le_succ, le_rfl⟩) (hmono n.le_succ) ih
  have := hT m
  rwa [hm m le_rfl] at this

omit [T2Space E] in
include hγ in
private theorem isClosedEmbedding_comp_neg : IsClosedEmbedding (fun t ↦ γ (-t)) :=
  hγ.comp (Homeomorph.neg ℝ).isClosedEmbedding

omit [TopologicalSpace E] [T2Space E] in
private theorem image_comp_neg_Icc (γ : ℝ → E) (a b : ℝ) :
    (fun t ↦ γ (-t)) '' Icc (-b) (-a) = γ '' Icc a b := by
  ext e
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩, by simp⟩

omit [TopologicalSpace E] [T2Space E] in
private theorem image_comp_neg_Ici (γ : ℝ → E) (a : ℝ) :
    (fun t ↦ γ (-t)) '' Ici (-a) = γ '' Iic a := by
  ext e
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, neg_le.mpr ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, neg_le_neg ht, by simp⟩

include hγ in
/- A primitive near one point of an interval extends to the interval, if the stalk cohomology
is locally constant along the rest of the interval. -/
private theorem exists_primitive_Icc_of_mem {p q r : ℝ} (hr : r ∈ Icc p q)
    (hS : ∀ t ∈ Icc p q, t ≠ r → γ t ∈ S) (hl : ∀ t ∈ Icc p q, t ≠ r → Γ.LocConst S (γ t))
    {i j : ℤ} (hij : i + 1 = j) (s : Γ.X j) (u₀ : Γ.X i)
    (h₀ : s - Γ.d i j u₀ ∈ Γ.van j {γ r})
    (hs : Γ.d j (j + 1) s ∈ Γ.van (j + 1) (γ '' Icc p q)) :
    ∃ u, s - Γ.d i j u ∈ Γ.van j (γ '' Icc p q) ∧ u - u₀ ∈ Γ.van i {γ r} := by
  obtain ⟨u₁, hu₁, hu₁'⟩ := Γ.exists_primitive_Icc hγ hr.2
    (fun t ht ↦ hS t ⟨hr.1.trans ht.1.le, ht.2⟩ ht.1.ne')
    (fun t ht ↦ hl t ⟨hr.1.trans ht.1.le, ht.2⟩ ht.1.ne') hij s u₀ h₀
    (Γ.van_anti (image_mono (Icc_subset_Icc_left hr.1)) hs)
  obtain ⟨u₂, hu₂, hu₂'⟩ := Γ.exists_primitive_Icc (isClosedEmbedding_comp_neg hγ)
    (neg_le_neg hr.1)
    (fun t ht ↦ hS (-t) ⟨le_neg.mpr ht.2, (neg_lt.mpr ht.1).le.trans hr.2⟩ (neg_lt.mpr ht.1).ne)
    (fun t ht ↦ hl (-t) ⟨le_neg.mpr ht.2, (neg_lt.mpr ht.1).le.trans hr.2⟩ (neg_lt.mpr ht.1).ne)
    hij s u₀ (by rwa [neg_neg]) (by
      rw [image_comp_neg_Icc]
      exact Γ.van_anti (image_mono (Icc_subset_Icc_right hr.2)) hs)
  rw [image_comp_neg_Icc] at hu₂
  rw [neg_neg] at hu₂'
  have hd : u₂ - u₁ ∈ Γ.van i (γ '' Icc p r ∩ γ '' Icc r q) := by
    rw [← image_inter hγ.injective, Icc_inter_Icc_eq_singleton hr.1 hr.2, image_singleton]
    simpa using sub_mem hu₂' hu₁'
  obtain ⟨w, hw, hw', -⟩ := Γ.exists_glue (hγ.isClosedMap _ isClosed_Icc)
    (hγ.isClosedMap _ isClosed_Icc) s u₂ u₁ hu₂ hu₁ hd
  rw [← image_union, Icc_union_Icc_eq_Icc hr.1 hr.2] at hw
  refine ⟨w, hw, ?_⟩
  have hsub : ({γ r} : Set E) ⊆ γ '' Icc p r :=
    singleton_subset_iff.mpr (mem_image_of_mem γ ⟨hr.1, le_rfl⟩)
  have h4 : u₂ - w ∈ Γ.van i {γ r} := Γ.van_anti hsub hw'
  have := sub_mem hu₂' h4
  rwa [sub_sub_sub_cancel_left] at this

include hγ in
/- Cocycles on the ray `[p, ∞)` are exact, if the stalk cohomology is locally constant along it. -/
private theorem exists_primitive_Ici {p : ℝ} (hS : ∀ t, p ≤ t → γ t ∈ S)
    (hl : ∀ t, p ≤ t → Γ.LocConst S (γ t)) {i j : ℤ} (hij : i + 1 = j) (s : Γ.X j)
    (hs : Γ.d j (j + 1) s ∈ Γ.van (j + 1) (γ '' Ici p)) :
    ∃ u, s - Γ.d i j u ∈ Γ.van j (γ '' Ici p) := by
  obtain ⟨M', hM'⟩ := (hγ.isCompact_preimage (Γ.isCompact_supp s)).bddAbove
  let M := max p (M' + 1)
  have hsM : s ∈ Γ.van j (γ '' Ici M) := by
    rw [mem_van, Set.disjoint_right]
    rintro _ ⟨t, ht, rfl⟩ hmem
    have h1 : t ≤ M' := hM' hmem
    have h2 : M' + 1 ≤ t := (le_max_right _ _).trans ht
    linarith
  obtain ⟨u, hu, hu'⟩ := Γ.exists_primitive_Icc (isClosedEmbedding_comp_neg hγ)
    (neg_le_neg (le_max_left p (M' + 1)))
    (fun t ht ↦ hS (-t) (le_neg.mpr ht.2)) (fun t ht ↦ hl (-t) (le_neg.mpr ht.2)) hij s 0
    (by
      rw [neg_neg, map_zero, sub_zero]
      have hM : ({γ M} : Set E) ⊆ γ '' Ici M :=
        singleton_subset_iff.mpr (mem_image_of_mem γ self_mem_Ici)
      exact Γ.van_anti hM hsM)
    (by
      rw [image_comp_neg_Icc]
      exact Γ.van_anti (image_mono Icc_subset_Ici_self) hs)
  rw [image_comp_neg_Icc] at hu
  rw [neg_neg] at hu'
  obtain ⟨w, hw, -⟩ := Γ.exists_glue (hγ.isClosedMap _ isClosed_Icc)
    (hγ.isClosedMap _ isClosed_Ici) s u 0 hu (by simpa using hsM) (by
      rw [← image_inter hγ.injective]
      have : Icc p M ∩ Ici M = {M} := by
        ext t
        simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_singleton_iff]
        exact ⟨fun h ↦ le_antisymm h.1.2 h.2, by
          rintro rfl
          exact ⟨⟨le_max_left _ _, le_rfl⟩, le_rfl⟩⟩
      rwa [this, image_singleton])
  rw [← image_union, Icc_union_Ici_eq_Ici (le_max_left _ _)] at hw
  exact ⟨w, hw⟩

include hγ in
/- Cocycles on the ray `(-∞, p]` are exact, if the stalk cohomology is locally constant along
it. -/
private theorem exists_primitive_Iic {p : ℝ} (hS : ∀ t, t ≤ p → γ t ∈ S)
    (hl : ∀ t, t ≤ p → Γ.LocConst S (γ t)) {i j : ℤ} (hij : i + 1 = j) (s : Γ.X j)
    (hs : Γ.d j (j + 1) s ∈ Γ.van (j + 1) (γ '' Iic p)) :
    ∃ u, s - Γ.d i j u ∈ Γ.van j (γ '' Iic p) := by
  have h := Γ.exists_primitive_Ici (isClosedEmbedding_comp_neg hγ) (p := -p)
    (fun t ht ↦ hS (-t) (neg_le.mpr ht)) (fun t ht ↦ hl (-t) (neg_le.mpr ht)) hij s
  rw [image_comp_neg_Ici] at h
  exact h hs

section Projection

variable {B : Type} [TopologicalSpace B] [T2Space B] (Γ : SoftComplex k (B × ℝ))

private theorem isClosedEmbedding_line (b : B) : IsClosedEmbedding (Prod.mk b : ℝ → B × ℝ) :=
  ⟨isEmbedding_prodMkRight b, by
    have : range (Prod.mk b : ℝ → B × ℝ) = Prod.fst ⁻¹' {b} := by
      ext ⟨x, t⟩
      simp [eq_comm]
    rw [this]
    exact isClosed_singleton.preimage continuous_fst⟩

private theorem isClosed_line {A : Set ℝ} (hA : IsClosed A) :
    IsClosed {p : B × (B × ℝ) | p.2 ∈ (Prod.mk p.1 : ℝ → B × ℝ) '' A} := by
  have : {p : B × (B × ℝ) | p.2 ∈ (Prod.mk p.1 : ℝ → B × ℝ) '' A} =
      {p | p.2.1 = p.1} ∩ (fun p ↦ p.2.2) ⁻¹' A := by
    ext ⟨b, x, t⟩
    simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨t', ht', h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ ht'⟩, fun ⟨h1, h2⟩ ↦ ⟨t, h2, h1.symm, rfl⟩⟩
  rw [this]
  exact (isClosed_eq (continuous_fst.comp continuous_snd) continuous_fst).inter
    (hA.preimage (continuous_snd.comp continuous_snd))

/- The section complex over `B` of the cohomology with compact supports of `{b} × A`. -/
private abbrev band (A : Set ℝ) (hA : IsClosed A) : SectionComplex k B :=
  Γ.family (fun b ↦ (Prod.mk b : ℝ → B × ℝ) '' A) (isClosed_line hA)

/- The cohomology of `{b} × A` is locally constant along `S` near `b₀`, and vanishes at `b₀` in
degrees greater than `c`. -/
private structure BandConst (A : Set ℝ) (hA : IsClosed A) (S : Set B) (b₀ : B) (c : ℤ) : Prop where
  isLocSys : ∀ j, ((Γ.band A hA).sys j).IsLocSys S b₀
  vanishAt : (Γ.band A hA).VanishAt c b₀

variable {Γ} {S : Set B} {b₀ : B} {c : ℤ}

private theorem BandConst.congr {A A' : Set ℝ} {hA : IsClosed A} (h : Γ.BandConst A hA S b₀ c)
    (e : A = A') (hA' : IsClosed A') : Γ.BandConst A' hA' S b₀ c := by subst e; exact h

/- Mayer–Vietoris for bands. -/
private theorem BandConst.union {A A' : Set ℝ} {hA : IsClosed A} {hA' : IsClosed A'}
    (h : Γ.BandConst A hA S b₀ (c + 1)) (h' : Γ.BandConst A' hA' S b₀ (c + 1))
    (hi : Γ.BandConst (A ∩ A') (hA.inter hA') S b₀ c) :
    Γ.BandConst (A ∪ A') (hA.union hA') S b₀ (c + 1) := by
  have e (b : B) : (Prod.mk b : ℝ → B × ℝ) '' (A ∪ A') = Prod.mk b '' A ∪ Prod.mk b '' A' :=
    image_union _ _ _
  have e' (b : B) : (Prod.mk b : ℝ → B × ℝ) '' (A ∩ A') = Prod.mk b '' A ∩ Prod.mk b '' A' :=
    image_inter (Prod.mk_right_injective b)
  have key : ∀ (T : B → Set (B × ℝ)) (hT : IsClosed {p : B × (B × ℝ) | p.2 ∈ T p.1})
      (T' : B → Set (B × ℝ)) (hT' : IsClosed {p : B × (B × ℝ) | p.2 ∈ T' p.1}), T = T' →
      Γ.family T hT = Γ.family T' hT' := by
    rintro T hT T' hT' rfl
    rfl
  have k1 := key _ (isClosed_line (hA.inter hA')) _
    (isClosed_inter (T₁ := fun b ↦ Prod.mk b '' A) (T₂ := fun b ↦ Prod.mk b '' A')
      (isClosed_line hA) (isClosed_line hA')) (funext e')
  have k2 := key _ (isClosed_line (hA.union hA')) _
    (isClosed_union (T₁ := fun b ↦ Prod.mk b '' A) (T₂ := fun b ↦ Prod.mk b '' A')
      (isClosed_line hA) (isClosed_line hA')) (funext e)
  constructor
  · unfold band
    rw [k2]
    refine Γ.isLocSys_union (isClosed_line hA) (isClosed_line hA') h.isLocSys h'.isLocSys ?_
    rw [← k1]
    exact hi.isLocSys
  · unfold band
    rw [k2]
    refine Γ.vanishAt_union (isClosed_line hA) (isClosed_line hA') h.vanishAt h'.vanishAt ?_
    rw [← k1]
    exact hi.vanishAt

/- The cohomology of a band is locally constant when that of the stalks is, along a continuous
section of the band from which primitives extend to the whole band. -/
private theorem bandConst_of_section {A : Set ℝ} (hA : IsClosed A) {r : B → ℝ} {S' : Set (B × ℝ)}
    (hb₀ : b₀ ∈ S) (hr : ContinuousWithinAt r S b₀) (hrA : ∀ᶠ b in 𝓝[S] b₀, r b ∈ A)
    (hS' : ∀ᶠ b in 𝓝[S] b₀, (b, r b) ∈ S') (h : Γ.LocConst S' (b₀, r b₀))
    (hv : Γ.stalks.VanishAt c (b₀, r b₀))
    (prim : ∀ᶠ b in 𝓝[S] b₀, ∀ i j : ℤ, i + 1 = j → ∀ (s : Γ.X j) (u₀ : Γ.X i),
      s - Γ.d i j u₀ ∈ Γ.van j {(b, r b)} →
      Γ.d j (j + 1) s ∈ Γ.van (j + 1) ((Prod.mk b : ℝ → B × ℝ) '' A) →
      ∃ u, s - Γ.d i j u ∈ Γ.van j ((Prod.mk b : ℝ → B × ℝ) '' A) ∧
        u - u₀ ∈ Γ.van i {(b, r b)}) :
    Γ.BandConst A hA S b₀ c := by
  have sub (b : B) (hb : r b ∈ A) : ({(b, r b)} : Set (B × ℝ)) ⊆ Prod.mk b '' A :=
    singleton_subset_iff.mpr (mem_image_of_mem (Prod.mk b) hb)
  have hrA₀ := hrA.self_of_nhdsWithin hb₀
  have prim₀ := prim.self_of_nhdsWithin hb₀
  have inj (b : B) (hprim : ∀ i j : ℤ, i + 1 = j → ∀ (s : Γ.X j) (u₀ : Γ.X i),
      s - Γ.d i j u₀ ∈ Γ.van j {(b, r b)} →
      Γ.d j (j + 1) s ∈ Γ.van (j + 1) ((Prod.mk b : ℝ → B × ℝ) '' A) →
      ∃ u, s - Γ.d i j u ∈ Γ.van j ((Prod.mk b : ℝ → B × ℝ) '' A) ∧
        u - u₀ ∈ Γ.van i {(b, r b)}) (j : ℤ) (m : Γ.X j) (hm : m ∈ ((Γ.band A hA).sys j).Z b)
      (hm' : m ∈ (Γ.stalks.sys j).N (b, r b)) : m ∈ ((Γ.band A hA).sys j).N b := by
    obtain ⟨u₀, hu₀⟩ := (Γ.stalks.mem_N (sub_add_cancel j 1)).mp hm'
    obtain ⟨u, hu, -⟩ := hprim _ _ (sub_add_cancel j 1) m u₀ hu₀ hm
    exact ((Γ.band A hA).mem_N (sub_add_cancel j 1)).mpr ⟨u, hu⟩
  constructor
  · intro j
    refine StalkSystem.IsLocSys.transfer (H' := Γ.stalks.sys j) LinearMap.id
      (fun b ↦ (b, r b)) (h j)
      (tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hr, hS'⟩)
      ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hrA] with b hb m hm
      exact Γ.van_anti (sub b hb) hm
    · exact fun m hm ↦ Γ.van_anti (sub b₀ hrA₀) hm
    · filter_upwards [hrA] with b hb m hm
      obtain ⟨u, hu⟩ := ((Γ.band A hA).mem_N (sub_add_cancel j 1)).mp hm
      exact (Γ.stalks.mem_N (sub_add_cancel j 1)).mpr ⟨u, Γ.van_anti (sub b hb) hu⟩
    · filter_upwards [prim] with b hprim m hm hm'
      exact inj b hprim j m hm hm'
    · exact fun m hm hm' ↦ inj b₀ prim₀ j m hm hm'
    · intro m hm
      obtain ⟨u, hu, hu'⟩ := prim₀ j (j + 1) rfl (Γ.d j (j + 1) m) 0
        (by rw [map_zero, sub_zero]; exact hm) (by rw [Γ.d_comp_d]; exact zero_mem _)
      rw [sub_zero] at hu'
      refine ⟨m - u, ?_, ?_⟩
      · change Γ.d j (j + 1) (m - u) ∈ Γ.van (j + 1) (Prod.mk b₀ '' A)
        rw [map_sub]
        exact hu
      · change m - (m - u) ∈ (Γ.stalks.sys j).N (b₀, r b₀)
        rw [sub_sub_cancel]
        exact Γ.stalks.V_le_N hu'
  · exact fun j hj m hm ↦ inj b₀ prim₀ j m hm (hv j hj (Γ.van_anti (sub b₀ hrA₀) hm))

private theorem bandConst_singleton {p : ℝ} {S' : Set (B × ℝ)} (hb₀ : b₀ ∈ S)
    (hS' : ∀ᶠ b in 𝓝[S] b₀, (b, p) ∈ S') (h : Γ.LocConst S' (b₀, p))
    (hv : Γ.stalks.VanishAt c (b₀, p)) : Γ.BandConst {p} isClosed_singleton S b₀ c :=
  bandConst_of_section _ hb₀ (r := fun _ ↦ p) continuousWithinAt_const
    (Eventually.of_forall fun _ ↦ rfl) hS' h hv (Eventually.of_forall fun b i j _ s u₀ h _ ↦
      ⟨u₀, by rwa [image_singleton], by simp⟩)

/- The band over a closed interval with one distinguished point in it. -/
private theorem bandConst_Icc {p q : ℝ} {r : B → ℝ} {S' S'' : Set (B × ℝ)} (hb₀ : b₀ ∈ S)
    (hr : ContinuousWithinAt r S b₀) (hr₀ : r b₀ ∈ Ioo p q)
    (hS' : ∀ᶠ b in 𝓝[S] b₀, (b, r b) ∈ S') (h : Γ.LocConst S' (b₀, r b₀))
    (hv : Γ.stalks.VanishAt c (b₀, r b₀))
    (hS'' : ∀ᶠ b in 𝓝[S] b₀, ∀ t ∈ Icc p q, t ≠ r b → (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t)) :
    Γ.BandConst (Icc p q) isClosed_Icc S b₀ c := by
  have hrA : ∀ᶠ b in 𝓝[S] b₀, r b ∈ Icc p q :=
    (hr.eventually (Ioo_mem_nhds hr₀.1 hr₀.2)).mono fun _ h ↦ Ioo_subset_Icc_self h
  refine bandConst_of_section _ hb₀ hr hrA hS' h hv ?_
  filter_upwards [hrA, hS''] with b hb hS'' i j hij s u₀ h₀ hs
  exact Γ.exists_primitive_Icc_of_mem (isClosedEmbedding_line b) hb
    (fun t ht ht' ↦ (hS'' t ht ht').1) (fun t ht ht' ↦ (hS'' t ht ht').2) hij s u₀ h₀ hs

/- The band over the ray `[p, ∞)`, without distinguished points. -/
private theorem bandConst_Ici {p : ℝ} {S'' : Set (B × ℝ)} (hb₀ : b₀ ∈ S)
    (hS'' : ∀ᶠ b in 𝓝[S] b₀, ∀ t, p ≤ t → (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t)) :
    Γ.BandConst (Ici p) isClosed_Ici S b₀ c := by
  have h (b : B) (hb : ∀ t, p ≤ t → (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t)) (j : ℤ) :
      ((Γ.band (Ici p) isClosed_Ici).sys j).Z b ≤ ((Γ.band (Ici p) isClosed_Ici).sys j).N b := by
    intro s hs
    obtain ⟨u, hu⟩ := Γ.exists_primitive_Ici (isClosedEmbedding_line b) (fun t ht ↦ (hb t ht).1)
      (fun t ht ↦ (hb t ht).2) (sub_add_cancel j 1) s hs
    exact ((Γ.band _ _).mem_N (sub_add_cancel j 1)).mpr ⟨u, hu⟩
  exact ⟨fun j ↦ StalkSystem.isLocSys_of_le (h b₀ (hS''.self_of_nhdsWithin hb₀) j)
    (hS''.mono fun b hb ↦ h b hb j), fun j _ ↦ h b₀ (hS''.self_of_nhdsWithin hb₀) j⟩

/- The band over the ray `(-∞, p]`, without distinguished points. -/
private theorem bandConst_Iic {p : ℝ} {S'' : Set (B × ℝ)} (hb₀ : b₀ ∈ S)
    (hS'' : ∀ᶠ b in 𝓝[S] b₀, ∀ t, t ≤ p → (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t)) :
    Γ.BandConst (Iic p) isClosed_Iic S b₀ c := by
  have h (b : B) (hb : ∀ t, t ≤ p → (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t)) (j : ℤ) :
      ((Γ.band (Iic p) isClosed_Iic).sys j).Z b ≤ ((Γ.band (Iic p) isClosed_Iic).sys j).N b := by
    intro s hs
    obtain ⟨u, hu⟩ := Γ.exists_primitive_Iic (isClosedEmbedding_line b) (fun t ht ↦ (hb t ht).1)
      (fun t ht ↦ (hb t ht).2) (sub_add_cancel j 1) s hs
    exact ((Γ.band _ _).mem_N (sub_add_cancel j 1)).mpr ⟨u, hu⟩
  exact ⟨fun j ↦ StalkSystem.isLocSys_of_le (h b₀ (hS''.self_of_nhdsWithin hb₀) j)
    (hS''.mono fun b hb ↦ h b hb j), fun j _ ↦ h b₀ (hS''.self_of_nhdsWithin hb₀) j⟩

/- The band over the ray `[p, ∞)`, with finitely many distinguished sections in it. -/
private theorem bandConst_Ici_of_sections (hb₀ : b₀ ∈ S) {S'' : Set (B × ℝ)}
    (hv : ∀ t, Γ.stalks.VanishAt c (b₀, t)) :
    ∀ (n : ℕ) (r : Fin n → B → ℝ) (S' : Fin n → Set (B × ℝ)) (p : ℝ),
      (∀ i, ContinuousWithinAt (r i) S b₀) → StrictMono (fun i ↦ r i b₀) → (∀ i, p < r i b₀) →
      (∀ i, ∀ᶠ b in 𝓝[S] b₀, (b, r i b) ∈ S' i) → (∀ i, Γ.LocConst (S' i) (b₀, r i b₀)) →
      (∀ᶠ b in 𝓝[S] b₀, ∀ t, p ≤ t → (∀ i, t ≠ r i b) →
        (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t)) →
      Γ.BandConst (Ici p) isClosed_Ici S b₀ (c + 1)
  | 0, r, S', p, hr, hmono, hp, hS', h, hS'' =>
    bandConst_Ici hb₀ (hS''.mono fun b hb t ht ↦ hb t ht fun i ↦ i.elim0)
  | n + 1, r, S', p, hr, hmono, hp, hS', h, hS'' => by
    -- choose a value separating the first distinguished section from the others
    obtain ⟨q, hq₀, hq⟩ : ∃ q, r 0 b₀ < q ∧ ∀ i : Fin n, q < r i.succ b₀ := by
      rcases n with _ | n
      · exact ⟨r 0 b₀ + 1, by linarith, fun i ↦ i.elim0⟩
      · obtain ⟨q, h1, h2⟩ := exists_between (hmono (Fin.succ_pos (0 : Fin (n + 1))))
        exact ⟨q, h1, fun i ↦ h2.trans_le (hmono.monotone (Fin.succ_le_succ_iff.mpr i.zero_le))⟩
    have hpq : p < q := (hp 0).trans hq₀
    have h0 : ∀ᶠ b in 𝓝[S] b₀, r 0 b < q := (hr 0).eventually (gt_mem_nhds hq₀)
    have hs : ∀ᶠ b in 𝓝[S] b₀, ∀ i : Fin n, q < r i.succ b :=
      eventually_all.mpr fun i ↦ (hr i.succ).eventually (lt_mem_nhds (hq i))
    have h1 : Γ.BandConst (Icc p q) isClosed_Icc S b₀ c := by
      refine bandConst_Icc hb₀ (hr 0) ⟨hp 0, hq₀⟩ (hS' 0) (h 0) (hv _) (S'' := S'') ?_
      filter_upwards [hS'', hs] with b hb hs t ht ht'
      refine hb t ht.1 fun i ↦ ?_
      induction i using Fin.cases with
      | zero => exact ht'
      | succ i => exact (ht.2.trans_lt (hs i)).ne
    have h2 : Γ.BandConst (Ici q) isClosed_Ici S b₀ (c + 1) := by
      refine bandConst_Ici_of_sections (S'' := S'') hb₀ hv n (fun i ↦ r i.succ)
        (fun i ↦ S' i.succ) q (fun i ↦ hr _)
        (fun i i' hi ↦ hmono (Fin.succ_lt_succ_iff.mpr hi)) hq (fun i ↦ hS' _)
        (fun i ↦ h _) ?_
      filter_upwards [hS'', h0] with b hb h0 t ht ht'
      refine hb t (hpq.le.trans ht) fun i ↦ ?_
      induction i using Fin.cases with
      | zero => exact (h0.trans_le ht).ne'
      | succ i => exact ht' i
    have hqS : ∀ᶠ b in 𝓝[S] b₀, (b, q) ∈ S'' ∧ Γ.LocConst S'' (b, q) := by
      filter_upwards [hS'', h0, hs] with b hb h0 hs
      refine hb q hpq.le fun i ↦ ?_
      induction i using Fin.cases with
      | zero => exact h0.ne'
      | succ i => exact (hs i).ne
    have h3 : Γ.BandConst {q} isClosed_singleton S b₀ c :=
      bandConst_singleton hb₀ (hqS.mono fun _ h ↦ h.1) (hqS.self_of_nhdsWithin hb₀).2 (hv _)
    have e : Icc p q ∩ Ici q = {q} := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm h.1.2 h.2, by rintro rfl; exact ⟨⟨hpq.le, le_rfl⟩, le_rfl⟩⟩
    exact ((BandConst.mk h1.isLocSys (h1.vanishAt.mono (by omega))).union h2
      (h3.congr e.symm (isClosed_Icc.inter isClosed_Ici))).congr
        (Icc_union_Ici_eq_Ici hpq.le) isClosed_Ici

/- Direct image with proper supports along `B × ℝ → B`: if the stalk cohomology is locally
constant along finitely many sections over `S`, continuous and distinct at `b₀`, and along their
complement in `S × ℝ`, then that of the direct image is locally constant along `S` near `b₀`. -/
private theorem locConst_map_fst (hb₀ : b₀ ∈ S) {S'' : Set (B × ℝ)}
    (hv : ∀ t, Γ.stalks.VanishAt c (b₀, t)) {n : ℕ} (r : Fin n → B → ℝ)
    (S' : Fin n → Set (B × ℝ)) (hr : ∀ i, ContinuousWithinAt (r i) S b₀)
    (hmono : StrictMono (fun i ↦ r i b₀)) (hS' : ∀ i, ∀ᶠ b in 𝓝[S] b₀, (b, r i b) ∈ S' i)
    (h : ∀ i, Γ.LocConst (S' i) (b₀, r i b₀))
    (hS'' : ∀ᶠ b in 𝓝[S] b₀, ∀ t, (∀ i, t ≠ r i b) → (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t)) :
    (Γ.map Prod.fst continuous_fst).LocConst S b₀ ∧
      (Γ.map Prod.fst continuous_fst).stalks.VanishAt (c + 1) b₀ := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ i, p < r i b₀ := by
    obtain ⟨M, hM⟩ := (finite_range fun i ↦ r i b₀).bddBelow
    exact ⟨M - 1, fun i ↦ by linarith [hM (mem_range_self i)]⟩
  have hs : ∀ᶠ b in 𝓝[S] b₀, ∀ i, p < r i b :=
    eventually_all.mpr fun i ↦ (hr i).eventually (lt_mem_nhds (hp i))
  have h1 := bandConst_Ici_of_sections hb₀ hv n r S' p hr hmono hp hS' h
    (hS''.mono fun b hb t _ ↦ hb t)
  have h2 : ∀ᶠ b in 𝓝[S] b₀, ∀ t, t ≤ p → (b, t) ∈ S'' ∧ Γ.LocConst S'' (b, t) := by
    filter_upwards [hS'', hs] with b hb hs t ht
    exact hb t fun i ↦ (ht.trans_lt (hs i)).ne
  have h3 : Γ.BandConst {p} isClosed_singleton S b₀ c :=
    bandConst_singleton hb₀ (h2.mono fun _ h ↦ (h p le_rfl).1)
      (h2.self_of_nhdsWithin hb₀ p le_rfl).2 (hv _)
  have e : Iic p ∩ Ici p = {p} := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_singleton_iff]
    exact ⟨fun h ↦ le_antisymm h.1 h.2, by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩
  have h4 : Γ.BandConst univ isClosed_univ S b₀ (c + 1) :=
    ((bandConst_Iic hb₀ h2).union h1 (h3.congr e.symm (isClosed_Iic.inter isClosed_Ici))).congr
      Iic_union_Ici isClosed_univ
  have hV (b : B) (j : ℤ) : (Γ.map Prod.fst continuous_fst).stalks.V b j =
      (Γ.band univ isClosed_univ).V b j := by
    ext s
    change s ∈ (Γ.map Prod.fst continuous_fst).van j {b} ↔ s ∈ Γ.van j (Prod.mk b '' univ)
    rw [mem_van_map]
    have : (Prod.fst : B × ℝ → B) ⁻¹' {b} = Prod.mk b '' univ := by
      ext ⟨x, t⟩
      simp [eq_comm]
    rw [this]
  have hZ (b : B) (j : ℤ) : ((Γ.map Prod.fst continuous_fst).stalks.sys j).Z b =
      ((Γ.band univ isClosed_univ).sys j).Z b := by
    change Submodule.comap _ _ = Submodule.comap _ _
    rw [hV]
  have hN (b : B) (j : ℤ) : ((Γ.map Prod.fst continuous_fst).stalks.sys j).N b =
      ((Γ.band univ isClosed_univ).sys j).N b := by
    change _ ⊔ _ = _ ⊔ _
    rw [hV]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · refine StalkSystem.IsLocSys.transfer (H' := (Γ.band univ isClosed_univ).sys j) LinearMap.id
      id (h4.isLocSys j) tendsto_id ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun b m hm ↦ (hZ b j).le hm
    · exact fun m hm ↦ (hZ b₀ j).le hm
    · exact Eventually.of_forall fun b m hm ↦ (hN b j).le hm
    · exact Eventually.of_forall fun b m _ hm ↦ (hN b j).ge hm
    · exact fun m _ hm ↦ (hN b₀ j).ge hm
    · exact fun m hm ↦ ⟨m, (hZ b₀ j).ge hm, by
        change m - m ∈ ((Γ.band univ isClosed_univ).sys j).N b₀
        rw [sub_self]
        exact zero_mem _⟩
  · rw [hZ, hN]
    exact h4.vanishAt j hj

end Projection

section Plane

variable {B : Type} [TopologicalSpace B] [T2Space B] {Γ : SoftComplex k (B × ℂ)} {S : Set B}
  {b₀ : B} {c : ℤ}

/- The real linear change of coordinates `z ↦ (Re z + θ Im z, Im z)`, relative to `B`. -/
private def shear (B : Type) (θ : ℝ) (p : B × ℂ) : (B × ℝ) × ℝ :=
  ((p.1, p.2.re + θ * p.2.im), p.2.im)

omit [T2Space B] in
private theorem isEmbedding_shear (θ : ℝ) : IsEmbedding (shear B θ) := by
  have hc : Continuous (shear B θ) := by unfold shear; fun_prop
  let g : (B × ℝ) × ℝ → B × ℂ := fun p ↦ (p.1.1, ⟨p.1.2 - θ * p.2, p.2⟩)
  have hg : Continuous g := by
    refine (continuous_fst.comp continuous_fst).prodMk ?_
    have : (fun p : (B × ℝ) × ℝ ↦ (⟨p.1.2 - θ * p.2, p.2⟩ : ℂ)) =
        fun p ↦ ((p.1.2 - θ * p.2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  refine Topology.IsEmbedding.of_leftInverse (f := g) (fun p ↦ ?_) hg hc
  refine Prod.ext rfl (Complex.ext ?_ rfl)
  simp [g, shear]

/- Some change of coordinates separates the first coordinates of finitely many complex
numbers. -/
private theorem exists_shear {n : ℕ} (z : Fin n → ℂ) (hz : Function.Injective z) :
    ∃ θ : ℝ, Function.Injective fun i ↦ (z i).re + θ * (z i).im := by
  let bad : Set ℝ := ⋃ p : Fin n × Fin n, {θ | p.1 ≠ p.2 ∧
    (z p.1).re + θ * (z p.1).im = (z p.2).re + θ * (z p.2).im}
  have hfin : bad.Finite := finite_iUnion fun p ↦ by
    refine Set.Subsingleton.finite ?_
    rintro θ ⟨hp, h⟩ θ' ⟨-, h'⟩
    by_contra hne
    have h1 : (θ - θ') * ((z p.1).im - (z p.2).im) = 0 := by linear_combination h - h'
    have h2 : (z p.1).im = (z p.2).im :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne))
    refine hp (hz (Complex.ext ?_ h2))
    rw [h2] at h
    linarith
  obtain ⟨θ, hθ⟩ := hfin.infinite_compl.nonempty
  refine ⟨θ, fun i j hij ↦ ?_⟩
  by_contra hne
  exact hθ (mem_iUnion.mpr ⟨(i, j), hne, hij⟩)

/-- Direct image with proper supports along `B × ℂ → B`: if the stalk cohomology vanishes in
degrees greater than `c` and is locally constant along finitely many sections over `S`, continuous
and distinct at a point `b₀` of `S`, and along their complement in `S × ℂ`, then that of the direct
image is locally constant along `S` near `b₀`, and vanishes at `b₀` in degrees greater than
`c + 2`. -/
public theorem locConst_map_fst_complex (hb₀ : b₀ ∈ S) {S'' : Set (B × ℂ)}
    (hv : ∀ e, Γ.stalks.VanishAt c e) {n : ℕ} (r : Fin n → B → ℂ) (S' : Fin n → Set (B × ℂ))
    (hr : ∀ i, ContinuousWithinAt (r i) S b₀) (hinj : Function.Injective fun i ↦ r i b₀)
    (hS' : ∀ i, ∀ᶠ b in 𝓝[S] b₀, (b, r i b) ∈ S' i) (h : ∀ i, Γ.LocConst (S' i) (b₀, r i b₀))
    (hS'' : ∀ᶠ b in 𝓝[S] b₀, ∀ z, (∀ i, z ≠ r i b) → (b, z) ∈ S'' ∧ Γ.LocConst S'' (b, z)) :
    (Γ.map Prod.fst continuous_fst).LocConst S b₀ ∧
      (Γ.map Prod.fst continuous_fst).stalks.VanishAt (c + 2) b₀ := by
  obtain ⟨θ, hθ⟩ := exists_shear _ hinj
  let a (i : Fin n) (b : B) : ℝ := (r i b).re + θ * (r i b).im
  have ha (i) : ContinuousWithinAt (a i) S b₀ :=
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt (hr i)).add
      (continuousWithinAt_const.mul (Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (hr i)))
  have hne : ∀ᶠ b in 𝓝[S] b₀, ∀ i j, i ≠ j → a i b ≠ a j b := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun b h ↦ absurd hij h
    · exact (((ha i).sub (ha j)).tendsto.eventually_ne
        (sub_ne_zero.mpr fun h ↦ hij (hθ h))).mono fun b h _ ↦ sub_ne_zero.mp h
  have hG := (eventually_mem_nhdsWithin (a := b₀) (s := S)).and
    (hS''.and (hne.and (eventually_all.mpr hS')))
  let G : Set B := {b | b ∈ S ∧ (∀ z, (∀ i, z ≠ r i b) → (b, z) ∈ S'' ∧ Γ.LocConst S'' (b, z)) ∧
    (∀ i j, i ≠ j → a i b ≠ a j b) ∧ ∀ i, (b, r i b) ∈ S' i}
  have hG : ∀ᶠ b in 𝓝[S] b₀, b ∈ G := hG
  have hb₀G : b₀ ∈ G := hG.self_of_nhdsWithin hb₀
  have hΦ := isEmbedding_shear (B := B) θ
  let Γ₂ := Γ.map (shear B θ) hΦ.continuous
  let Γ₁ := Γ₂.map Prod.fst continuous_fst
  have hz (b : B) (x t : ℝ) : ((b, x), t) = shear B θ (b, ⟨x - θ * t, t⟩) := by
    simp [shear]
  let T'' : Set (B × ℝ) := {p | p.1 ∈ G ∧ ∀ i, p.2 ≠ a i p.1}
  have hA (b : B) (hb : b ∈ G) (x : ℝ) (hx : ∀ i, x ≠ a i b) :
      Γ₁.LocConst T'' (b, x) ∧ Γ₁.stalks.VanishAt (c + 1) (b, x) := by
    refine locConst_map_fst (Γ := Γ₂) (S := T'') (S'' := shear B θ '' S'') ⟨hb, hx⟩
      (fun t ↦ Γ.vanishAt_map hΦ hv _) (n := 0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) ?_
    filter_upwards [eventually_mem_nhdsWithin] with ⟨b', x'⟩ hb' t _
    have h1 := hb'.1.2.1 ⟨x' - θ * t, t⟩ fun i hi ↦ hb'.2 i (by simp [a, ← hi])
    rw [hz]
    exact ⟨mem_image_of_mem _ h1.1, h1.2.map hΦ⟩
  let T' (i : Fin n) : Set (B × ℝ) := (fun b ↦ (b, a i b)) '' G
  have hB (i : Fin n) : Γ₁.LocConst (T' i) (b₀, a i b₀) ∧
      Γ₁.stalks.VanishAt (c + 1) (b₀, a i b₀) := by
    refine locConst_map_fst (Γ := Γ₂) (S := T' i) (S'' := shear B θ '' S'')
      (mem_image_of_mem _ hb₀G) (fun t ↦ Γ.vanishAt_map hΦ hv _) (n := 1)
      (fun _ p ↦ (r i p.1).im) (fun _ ↦ shear B θ '' S' i) (fun _ ↦ ?_)
      (Subsingleton.strictMono _) (fun _ ↦ ?_) (fun _ ↦ (h i).map hΦ) ?_
    · refine Complex.continuous_im.continuousAt.comp_continuousWithinAt ?_
      refine ContinuousWithinAt.comp (t := S) (f := Prod.fst) (hr i)
        continuous_fst.continuousWithinAt ?_
      rintro _ ⟨b, hb, rfl⟩
      exact hb.1
    · filter_upwards [eventually_mem_nhdsWithin]
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨(b, r i b), hb.2.2.2 i, rfl⟩
    · filter_upwards [eventually_mem_nhdsWithin]
      rintro _ ⟨b, hb, rfl⟩ t ht
      have h1 := hb.2.1 ⟨a i b - θ * t, t⟩ fun j hj ↦ by
        by_cases hij : i = j
        · subst hij
          exact ht 0 (by simp [← hj])
        · exact hb.2.2.1 i j hij (by simp [a, ← hj])
      change ((b, a i b), t) ∈ _ ∧ Γ₂.LocConst _ ((b, a i b), t)
      rw [hz]
      exact ⟨mem_image_of_mem _ h1.1, h1.2.map hΦ⟩
  have hmono : StrictMono fun i ↦ a (Tuple.sort (fun i ↦ a i b₀) i) b₀ :=
    (Tuple.monotone_sort fun i ↦ a i b₀).strictMono_of_injective
      (hθ.comp (Tuple.sort fun i ↦ a i b₀).injective)
  have key := locConst_map_fst (Γ := Γ₁) (S := S) (b₀ := b₀) (c := c + 1) (S'' := T'') hb₀
    (fun t ↦ by
      by_cases ht : ∃ i, t = a i b₀
      · obtain ⟨i, rfl⟩ := ht
        exact (hB i).2
      · push Not at ht
        exact (hA b₀ hb₀G t ht).2)
    (fun i ↦ a (Tuple.sort (fun i ↦ a i b₀) i)) (fun i ↦ T' (Tuple.sort (fun i ↦ a i b₀) i))
    (fun i ↦ ha _) hmono (fun i ↦ hG.mono fun b hb ↦ mem_image_of_mem _ hb) (fun i ↦ (hB _).1)
    (hG.mono fun b hb t ht ↦ by
      have ht' (i : Fin n) : t ≠ a i b := by
        have := ht ((Tuple.sort (fun i ↦ a i b₀)).symm i)
        rwa [Equiv.apply_symm_apply] at this
      exact ⟨⟨hb, ht'⟩, (hA b hb t ht').1⟩)
  have e : Γ₁.map Prod.fst continuous_fst = Γ.map Prod.fst continuous_fst := by
    rw [show Γ₁.map Prod.fst continuous_fst = _ from map_map Γ₂ _ _ _ _]
    exact map_map Γ _ _ _ _
  rw [e, add_assoc] at key
  exact key

end Plane

end SoftComplex

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
