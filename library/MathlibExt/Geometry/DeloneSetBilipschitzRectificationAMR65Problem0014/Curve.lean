/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Gluing
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic

/-!
# Cutting a polygonal circle at a supporting vertex

A marking records finitely many points outside which connected arcs are straight. Starting
at a farthest point, stop in each direction at the first mark. The remaining compact arc is
covered by segments joining its marks and cannot meet the two initial sides elsewhere.
-/

open Set Function Metric Filter Topology
open scoped Real

namespace MathlibExt.Geometry.PlanarFilling

/-- Every connected piece of `K` avoiding the finitely many marks `V` is straight. -/
public structure Marking (K V : Set ℂ) : Prop where
  finite : V.Finite
  sub : V ⊆ K
  straight : ∀ s ⊆ K \ V, IsPreconnected s → Convex ℝ s

/-- The two sides meeting at a farthest vertex, and the remaining arc `C`. -/
public structure Corner (K V C : Set ℂ) (p a b : ℂ) : Prop where
  top : ∀ x ∈ K, ‖x‖ ≤ ‖p‖
  vp : p ∈ V
  va : a ∈ V
  vb : b ∈ V
  pa : p ≠ a
  pb : p ≠ b
  ab : a ≠ b
  ca : a ∈ C
  cb : b ∈ C
  compact : IsCompact C
  split : K = segment ℝ p a ∪ segment ℝ p b ∪ C
  sides : ∀ x ∈ segment ℝ p a, x ∈ segment ℝ p b → x = p
  left : ∀ x ∈ C, x ∈ segment ℝ p a → x = a
  right : ∀ x ∈ C, x ∈ segment ℝ p b → x = b
  cover : ∀ x ∈ C, ∃ i ∈ C ∩ V, ∃ j ∈ C ∩ V, x ∈ segment ℝ i j ∧ segment ℝ i j ⊆ C
  base : segment ℝ a b ⊆ C → C = segment ℝ a b

variable {K V : Set ℂ} {γ : ℝ → ℂ} {l r : ℝ}

private theorem arc_eq (hc : Continuous γ) (hi : InjOn γ (Icc l r))
    (hs : segment ℝ (γ l) (γ r) ⊆ γ '' Icc l r) : γ '' Icc l r = segment ℝ (γ l) (γ r) := by
  refine Subset.antisymm ?_ hs
  rintro _ ⟨t, ht, rfl⟩
  have h := (convex_segment (γ l) (γ r) : Convex ℝ _).isPreconnected
  have hsub : segment ℝ (γ l) (γ r) ⊆ γ '' Icc l t ∪ γ '' Icc t r := by
    rwa [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
  obtain ⟨y, hy, ⟨u, hu, eu⟩, v, hv, ev⟩ := isPreconnected_closed_iff.mp h _ _
    (isCompact_Icc.image hc).isClosed (isCompact_Icc.image hc).isClosed hsub
    ⟨_, left_mem_segment .., l, left_mem_Icc.mpr ht.1, rfl⟩
    ⟨_, right_mem_segment .., r, right_mem_Icc.mpr ht.2, rfl⟩
  have huv := hi (Icc_subset_Icc le_rfl ht.2 hu) (Icc_subset_Icc ht.1 le_rfl hv)
    (eu.trans ev.symm)
  rwa [← le_antisymm hu.2 (huv.symm ▸ hv.1), eu]

private theorem Marking.interval (h : Marking K V) (hc : Continuous γ)
    (hi : InjOn γ (Icc l r)) (hlt : l < r) (ha : MapsTo γ (Ioo l r) (K \ V)) :
    γ '' Icc l r = segment ℝ (γ l) (γ r) := by
  have hs := (h.straight _ ha.image_subset (isPreconnected_Ioo.image _ hc.continuousOn)).closure
  have he : closure (γ '' Ioo l r) = γ '' Icc l r := by
    refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hc).isClosed) ?_
    rw [← closure_Ioo hlt.ne]
    exact image_closure_subset_closure_image hc
  rw [he] at hs
  exact arc_eq hc hi (hs.segment_subset (mem_image_of_mem _ (left_mem_Icc.mpr hlt.le))
    (mem_image_of_mem _ (right_mem_Icc.mpr hlt.le)))

private theorem Marking.cover_arc (h : Marking K V) (hc : Continuous γ)
    (hi : InjOn γ (Icc l r)) (hk : range γ ⊆ K) (hl : γ l ∈ V) (hr : γ r ∈ V) :
    ∀ x ∈ γ '' Icc l r, ∃ i ∈ (γ '' Icc l r) ∩ V, ∃ j ∈ (γ '' Icc l r) ∩ V,
      x ∈ segment ℝ i j ∧ segment ℝ i j ⊆ γ '' Icc l r := by
  rintro _ ⟨t, ht, rfl⟩
  have hclosed := h.finite.isClosed.preimage hc
  obtain ⟨u, ⟨hu, eu⟩, hmax⟩ := (isCompact_Icc.inter_right hclosed).exists_isGreatest
    ⟨l, left_mem_Icc.mpr ht.1, hl⟩
  obtain ⟨v, ⟨hv, ev⟩, hmin⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast
    ⟨r, right_mem_Icc.mpr ht.2, hr⟩
  have sub := Icc_subset_Icc hu.1 hv.2
  refine ⟨γ u, ⟨mem_image_of_mem _ (sub (left_mem_Icc.mpr (hu.2.trans hv.1))), eu⟩,
    γ v, ⟨mem_image_of_mem _ (sub (right_mem_Icc.mpr (hu.2.trans hv.1))), ev⟩, ?_⟩
  rcases (hu.2.trans hv.1).eq_or_lt with he | he
  · subst v
    have := le_antisymm hu.2 hv.1
    subst t
    simpa using mem_image_of_mem γ ht
  have hm : MapsTo γ (Ioo u v) (K \ V) := by
    intro w hw
    refine ⟨hk (mem_range_self _), fun hn ↦ ?_⟩
    rcases le_total w t with hwt | hwt
    · exact hw.1.not_ge (hmax ⟨⟨hu.1.trans hw.1.le, hwt⟩, hn⟩)
    · exact hw.2.not_ge (hmin ⟨⟨hwt, hw.2.le.trans hv.2⟩, hn⟩)
  rw [← h.interval hc (hi.mono sub) he hm]
  exact ⟨mem_image_of_mem _ ⟨hu.2, hv.1⟩, image_mono sub⟩

private theorem marked_max (h : Marking K V) (hc : Continuous γ) (hk : range γ = K)
    (hi : ∀ s t, |s - t| < 2 * π → γ s = γ t → s = t)
    (l : ℝ) (hm : ∀ x ∈ K, ‖x‖ ≤ ‖γ l‖) : γ l ∈ V := by
  by_contra hn
  have hu := (h.finite.isClosed.isOpen_compl.preimage hc).mem_nhds (x := l) hn
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨δ, hd, hδ⟩ := exists_between (lt_min hε Real.pi_pos)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ
  have hinj : InjOn γ (Icc (l - δ) (l + δ)) := by
    intro x hx y hy
    apply hi
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hs : MapsTo γ (Ioo (l - δ) (l + δ)) (K \ V) := by
    intro x hx
    refine ⟨hk ▸ mem_range_self _, he ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hl : l ∈ Icc (l - δ) (l + δ) := by constructor <;> linarith
  have hlr : l - δ < l + δ := by linarith
  have hs' := mem_image_of_mem γ hl
  rw [h.interval hc hinj hlr hs] at hs'
  have hleft := left_mem_Icc.mpr hlr.le
  have hright := right_mem_Icc.mpr hlr.le
  have hop := mem_openSegment_of_ne_left_right
    (fun he ↦ (show l - δ ≠ l by linarith) (hinj hleft hl he))
    (fun he ↦ (show l + δ ≠ l by linarith) (hinj hright hl he)) hs'
  have hball (x) : γ x ∈ closedBall (0 : ℂ) ‖γ l‖ := by
    rw [mem_closedBall, dist_zero_right]
    exact hm _ (hk ▸ mem_range_self _)
  have ht := (strictConvex_closedBall ℝ _ _).openSegment_subset (hball _) (hball _)
    (fun he ↦ hlr.ne (hinj hleft hright he)) hop
  have hp : ‖γ l‖ ≠ 0 := by
    intro hz
    have hz' : γ (l + δ) = γ l := by
      have hm' := hm _ (show γ (l + δ) ∈ K from hk ▸ mem_range_self _)
      rw [hz, norm_le_zero_iff] at hm'
      exact hm'.trans (norm_eq_zero.mp hz).symm
    exact (show l + δ ≠ l by linarith) (hinj hright hl hz')
  rw [interior_closedBall _ hp, mem_ball, dist_zero_right] at ht
  exact lt_irrefl _ ht

public theorem Marking.corner (h : Marking K V) {f : ℂ → ℂ} (hf : Chart (sphere 0 1) f)
    (he : f '' sphere 0 1 = K) : ∃ C p a b, Corner K V C p a b := by
  let γ := f ∘ circleMap 0 1
  have hrange : range γ = K := by
    rw [show γ = f ∘ circleMap 0 1 from rfl, range_comp, range_circleMap, abs_one, he]
  have hcm (x : ℝ) := circleMap_mem_sphere (0 : ℂ) zero_le_one x
  have hc : Continuous γ := continuousOn_univ.mp
    (hf.cont.comp (continuous_circleMap _ _).continuousOn (fun x _ ↦ hcm x))
  have hi (x y : ℝ) (hd : |x - y| < 2 * π) (heq : γ x = γ y) : x = y :=
    eq_of_circleMap_eq one_ne_zero hd (hf.inj (hcm x) (hcm y) heq)
  have hmem (x : ℝ) : γ x ∈ K := hrange ▸ mem_range_self _
  have hK : IsCompact K := he ▸ (isCompact_sphere _ _).image_of_continuousOn hf.cont
  obtain ⟨p, hp, hm⟩ := hK.exists_isMaxOn ⟨_, hmem 0⟩ continuous_norm.continuousOn
  have hpr : p ∈ range γ := hrange.symm ▸ hp
  obtain ⟨l, rfl⟩ := hpr
  let r := l + 2 * π
  have hlr : l < r := lt_add_of_pos_right l Real.two_pi_pos
  have hclose : γ r = γ l := congrArg f (periodic_circleMap 0 1 l)
  have hV := marked_max h hc hrange hi l (fun _ hx ↦ hm hx)
  have hfull : γ '' Icc l r = K := by
    rw [← hrange]
    exact ((periodic_circleMap 0 1).comp f).image_Icc Real.two_pi_pos l
  have hl : InjOn γ (Ico l r) := by
    intro x hx y hy
    apply hi
    rw [abs_lt]
    unfold r at hx hy
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hr : InjOn γ (Ioc l r) := by
    intro x hx y hy
    apply hi
    rw [abs_lt]
    unfold r at hx hy
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  let S := Icc l r ∩ γ ⁻¹' (V \ {γ l})
  have hS : IsCompact S := isCompact_Icc.inter_right ((h.finite.sdiff).isClosed.preimage hc)
  have htime {x : ℝ} (hx : x ∈ S) : x ∈ Ioo l r := by
    exact ⟨hx.1.1.lt_of_ne (fun he ↦ hx.2.2 (congrArg γ he.symm)),
      hx.1.2.lt_of_ne (fun he ↦ hx.2.2 ((congrArg γ he).trans hclose))⟩
  have memS {t : ℝ} (ht : t ∈ Ioo l r) (hv : γ t ∈ V) : t ∈ S :=
    ⟨Ioo_subset_Icc_self ht, hv, fun he ↦ ht.1.ne (hl (left_mem_Ico.mpr hlr)
      (Ioo_subset_Ico_self ht) (show γ t = γ l from he).symm)⟩
  have left (a : ℝ) (ha : a ∈ Ioo l r) (hmin : ∀ t ∈ S, a ≤ t) :
      γ '' Icc l a = segment ℝ (γ l) (γ a) := by
    have hin : Icc l a ⊆ Ico l r := fun _ hx ↦ ⟨hx.1, hx.2.trans_lt ha.2⟩
    apply h.interval hc (hl.mono hin) ha.1
    exact fun t ht ↦ ⟨hmem _, fun hv ↦ ht.2.not_ge
      (hmin t (memS ⟨ht.1, ht.2.trans ha.2⟩ hv))⟩
  have right (b : ℝ) (hb : b ∈ Ioo l r) (hmax : ∀ t ∈ S, t ≤ b) :
      γ '' Icc b r = segment ℝ (γ l) (γ b) := by
    rw [← hclose, segment_symm]
    have hin : Icc b r ⊆ Ioc l r := fun _ hx ↦ ⟨hb.1.trans_le hx.1, hx.2⟩
    apply h.interval hc (hr.mono hin) hb.2
    exact fun t ht ↦ ⟨hmem _, fun hv ↦ ht.1.not_ge
      (hmax t (memS ⟨hb.1.trans ht.1, ht.2⟩ hv))⟩
  have no (a : ℝ) (ha : a ∈ Ioo l r) (hmin : ∀ t ∈ S, a ≤ t) (hmax : ∀ t ∈ S, t ≤ a) :
      False := by
    obtain ⟨u, hu, hu'⟩ := exists_between ha.1
    have hu₁ := mem_image_of_mem γ (show u ∈ Icc l a from ⟨hu.le, hu'.le⟩)
    rw [left a ha hmin, ← right a ha hmax] at hu₁
    obtain ⟨v, hv, heq⟩ := hu₁
    have hvu := hr ⟨ha.1.trans_le hv.1, hv.2⟩ ⟨hu, (hu'.trans ha.2).le⟩ heq
    exact hu'.not_ge (hvu ▸ hv.1)
  have hnonempty : S.Nonempty := by
    by_contra hn
    obtain ⟨a, ha, hb⟩ := exists_between hlr
    exact no a ⟨ha, hb⟩ (fun t ht ↦ (hn ⟨t, ht⟩).elim) (fun t ht ↦ (hn ⟨t, ht⟩).elim)
  obtain ⟨a, ha, hmin⟩ := hS.exists_isLeast hnonempty
  obtain ⟨b, hb, hmax⟩ := hS.exists_isGreatest hnonempty
  have hla := htime ha
  have hrb := htime hb
  have hab : a < b := (hmin hb).lt_of_ne fun he ↦ no a hla (fun _ ht ↦ hmin ht)
    (fun _ ht ↦ he.symm ▸ hmax ht)
  have hleft := left a hla (fun _ ht ↦ hmin ht)
  have hright := right b hrb (fun _ ht ↦ hmax ht)
  have hsub₁ : Icc a b ⊆ Ico l r := fun _ ht ↦
    ⟨hla.1.le.trans ht.1, ht.2.trans_lt hrb.2⟩
  have hsub₂ : Icc a b ⊆ Ioc l r := fun _ ht ↦
    ⟨hla.1.trans_le ht.1, ht.2.trans hrb.2.le⟩
  have hseg := hl.mono hsub₁
  refine ⟨γ '' Icc a b, γ l, γ a, γ b, fun _ hx ↦ hm hx, hV, ha.2.1, hb.2.1,
    fun he ↦ ha.2.2 he.symm, fun he ↦ hb.2.2 he.symm,
    fun he ↦ hab.ne (hseg (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) he),
    mem_image_of_mem _ (left_mem_Icc.mpr hab.le), mem_image_of_mem _ (right_mem_Icc.mpr hab.le),
    isCompact_Icc.image hc, ?_, ?_, ?_, ?_,
    h.cover_arc hc hseg hrange.subset ha.2.1 hb.2.1, arc_eq hc hseg⟩
  · rw [← hleft, ← hright, union_right_comm, ← image_union, ← image_union,
      Icc_union_Icc_eq_Icc hla.1.le hab.le, Icc_union_Icc_eq_Icc hrb.1.le hrb.2.le, hfull]
  · rw [← hleft, ← hright]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    rcases hx.1.eq_or_lt with heq | hlt
    · rw [heq]
    have hxy := hr ⟨hrb.1.trans_le hy.1, hy.2⟩ ⟨hlt, hx.2.trans hla.2.le⟩ he
    linarith [hy.1, hx.2]
  · rw [← hleft]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy := hl ⟨hy.1, hy.2.trans_lt hla.2⟩ (hsub₁ hx) he
    rw [le_antisymm (hxy ▸ hy.2) hx.1]
  · rw [← hright]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy := hr ⟨hrb.1.trans_le hy.1, hy.2⟩ (hsub₂ hx) he
    rw [le_antisymm hx.2 (hxy ▸ hy.1)]

end MathlibExt.Geometry.PlanarFilling
