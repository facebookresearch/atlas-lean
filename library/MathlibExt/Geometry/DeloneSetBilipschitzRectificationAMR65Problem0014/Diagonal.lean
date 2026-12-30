/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Curve
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# An interior diagonal at a supporting corner

Send the corner to `0` and its neighbors to `1` and `I`. The first positive level of
`re + im` occupied by another mark in the corner triangle gives a visible vertex. If no
vertex intervenes, one may cut off the triangle itself.
-/

open Set Function Metric Filter Topology Complex

namespace MathlibExt.Geometry.PlanarFilling

variable {K V C U : Set ℂ} {p a b : ℂ}

private theorem Corner.behind (h : Corner K V C p a b) {x : ℂ} (hx : x ∈ K) (hpx : p ≠ x)
    {t : ℝ} (ht : t < 0) : t • (x - p) + p ∉ K := by
  intro hy
  let y := t • (x - p) + p
  have hn : 0 < ‖p‖ := by
    by_contra! he
    have hh := h.top x hx
    exact hpx ((norm_le_zero_iff.mp he).trans (norm_le_zero_iff.mp (hh.trans he)).symm)
  have hor : 0 < 1 - t := by linarith
  have hop : p ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image]
    refine ⟨(1 - t)⁻¹, ⟨inv_pos.mpr hor, (inv_lt_one₀ hor).mpr (by linarith)⟩, ?_⟩
    simp only [y, Complex.real_smul, ofReal_sub, ofReal_inv, ofReal_one]
    have hne : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast hor.ne'
    field_simp; ring
  have hxy : x ≠ y := by
    intro he
    rw [← he] at hop
    exact hpx (by simpa using hop)
  have hm {z : ℂ} (hz : z ∈ K) : z ∈ closedBall (0 : ℂ) ‖p‖ := by
    rw [mem_closedBall, dist_zero_right]; exact h.top z hz
  have hin := (strictConvex_closedBall ℝ _ _).openSegment_subset (hm hx) (hm hy) hxy hop
  rw [interior_closedBall _ hn.ne', mem_ball, dist_zero_right] at hin
  exact lt_irrefl _ hin

private theorem Corner.frame (h : Corner K V C p a b) :
    ∃ e : ℂ ≃ᵃ[ℝ] ℂ, e 0 = p ∧ e 1 = a ∧ e I = b := by
  have line {x y : ℂ} {t : ℝ} (ht : t ∈ Icc 0 1) (he : x - p = t • (y - p)) :
      x ∈ segment ℝ p y := by
    rw [segment_eq_image_lineMap]
    refine ⟨_, ht, ?_⟩
    rw [AffineMap.lineMap_apply]
    change t • (y - p) + p = x
    rw [← he, sub_add_cancel]
  have notmul (t : ℝ) (he : a - p = t • (b - p)) : False := by
    rcases lt_or_ge t 0 with ht | ht
    · apply h.behind (x := b) (by rw [h.split]; exact .inr h.cb) h.pb ht
      rw [← he, sub_add_cancel, h.split]; exact .inr h.ca
    rcases le_or_gt t 1 with ht' | ht'
    · exact h.pa (h.sides a (right_mem_segment ..) (line ⟨ht, ht'⟩ he)).symm
    · have ht₀ := zero_lt_one.trans ht'
      have hv : b - p = t⁻¹ • (a - p) := by rw [he, inv_smul_smul₀ ht₀.ne']
      exact h.pb (h.sides b (line ⟨inv_nonneg.mpr ht, (inv_lt_one₀ ht₀).mpr ht' |>.le⟩ hv)
        (right_mem_segment ..)).symm
  let L := reLm.smulRight (a - p) + imLm.smulRight (b - p)
  have val (x : ℂ) : L x = x.re • (a - p) + x.im • (b - p) := rfl
  have ker (x : ℂ) (hx : L x = 0) : x = 0 := by
    rw [val] at hx
    by_cases hr : x.re = 0
    · rw [hr, zero_smul, zero_add] at hx
      have hi := (smul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr h.pb.symm)
      exact Complex.ext (by simpa) (by simpa)
    · exfalso
      apply notmul (x.re⁻¹ * -x.im)
      rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hx, inv_smul_smul₀ hr]
  have hi : Injective L := by
    intro x y he
    exact sub_eq_zero.mp (ker _ (by rw [map_sub, he, sub_self]))
  let M := LinearEquiv.ofInjectiveEndo L hi
  let e := M.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ p)
  have ev (x : ℂ) : e x = L x + p := rfl
  exact ⟨e, by simp [ev], by simp [ev, val], by simp [ev, val]⟩

private theorem on_real {z : ℂ} : z ∈ segment ℝ (0 : ℂ) 1 ↔ z.im = 0 ∧ z.re ∈ Icc 0 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; simp [ht]
  · rintro ⟨hi, hr⟩
    exact ⟨_, hr, by apply Complex.ext <;> simp [hi]⟩

private theorem on_imag {z : ℂ} : z ∈ segment ℝ (0 : ℂ) I ↔ z.re = 0 ∧ z.im ∈ Icc 0 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; simp [ht]
  · rintro ⟨hr, hi⟩
    exact ⟨_, hi, by apply Complex.ext <;> simp [hr]⟩

private theorem on_base {z : ℂ} : z ∈ segment ℝ (1 : ℂ) I ↔
    0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im = 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [ht.1, ht.2]
  · rintro ⟨hx, hy, he⟩
    refine ⟨z.im, ⟨hy, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp
    linarith

private def wedge (t : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < t}

private theorem wedge_convex (t : ℝ) : Convex ℝ (wedge t) := by
  have hx := convex_halfSpace_gt reLm.isLinear 0
  have hy := convex_halfSpace_gt imLm.isLinear 0
  have ht := convex_halfSpace_lt (reLm + imLm).isLinear t
  exact hx.inter (hy.inter ht)

private theorem wedge_open (t : ℝ) : IsOpen (wedge t) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt (continuous_re.add continuous_im) continuous_const))

private theorem propagation {s : Set ℂ} (hs : IsPreconnected s) (hu : IsOpen U)
    (hm : (s ∩ U).Nonempty) (hd : Disjoint s (frontier U)) : s ⊆ U := by
  apply hs.subset_of_closure_inter_subset hu hm
  rintro x ⟨hx, hxs⟩
  exact Classical.byContradiction fun hn ↦ disjoint_left.mp hd hxs
    (by rw [hu.frontier_eq]; exact ⟨hx, hn⟩)

private structure Model (K V C U : Set ℂ) : Prop where
  split : K = segment ℝ (0 : ℂ) 1 ∪ segment ℝ 0 I ∪ C
  compact : IsCompact C
  left : ∀ x ∈ C, x ∈ segment ℝ (0 : ℂ) 1 → x = 1
  right : ∀ x ∈ C, x ∈ segment ℝ (0 : ℂ) I → x = I
  cover : ∀ x ∈ C, ∃ i ∈ C ∩ V, ∃ j ∈ C ∩ V, x ∈ segment ℝ i j ∧ segment ℝ i j ⊆ C
  base : segment ℝ (1 : ℂ) I ⊆ C → C = segment ℝ (1 : ℂ) I
  marks : (0 : ℂ) ∈ V ∧ (1 : ℂ) ∈ V ∧ I ∈ V
  fin : V.Finite
  op : IsOpen U
  conn : IsPreconnected U
  fr : frontier U = K
  neg : ∀ t : ℝ, t < 0 → (t : ℂ) ∉ U ∧ (t : ℂ) * I ∉ U

private theorem Corner.model (h : Corner K V C p a b) (hv : V.Finite)
    (hu : IsOpen U) (hc : IsPreconnected U) (hf : frontier U = K) (hb : Bornology.IsBounded U)
    {e : ℂ ≃ᵃ[ℝ] ℂ} (ep : e 0 = p) (ea : e 1 = a) (eb : e I = b) :
    Model (e ⁻¹' K) (e ⁻¹' V) (e ⁻¹' C) (e ⁻¹' U) := by
  let E := e.toContinuousAffineEquiv.toHomeomorph
  have seg (x y : ℂ) : e '' segment ℝ x y = segment ℝ (e x) (e y) :=
    image_segment ℝ e.toAffineMap x y
  have back (x y : ℂ) : e ⁻¹' segment ℝ (e x) (e y) = segment ℝ x y := by
    rw [← seg, preimage_image_eq _ e.injective]
  have ng {x : ℂ} (hx : x ∈ K) (hpx : p ≠ x) {t : ℝ} (ht : t < 0) :
      t • (x - p) + p ∉ U := by
    intro he
    let f (s : ℝ) := s • (x - p) + p
    have hcont : Continuous f := (continuous_id.smul continuous_const).add continuous_const
    have hd : Disjoint (f '' Iio 0) (frontier U) := by
      rw [hf, disjoint_left]
      rintro _ ⟨r, hr, rfl⟩; exact h.behind hx hpx hr
    have hs := propagation (isPreconnected_Iio.image f hcont.continuousOn) hu
      ⟨_, ⟨t, ht, rfl⟩, he⟩ hd
    obtain ⟨R, hR⟩ := hb.subset_closedBall p
    have hp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpx.symm)
    obtain ⟨r, hr, hr'⟩ := exists_between (show max 0 (R / ‖x - p‖) < max 0 (R / ‖x - p‖) + 1 by
      linarith)
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hr
    have hh := hR (hs (mem_image_of_mem f (show -r ∈ Iio 0 from neg_neg_of_pos h₁)))
    exact (div_lt_iff₀ hp |>.mp h₂).not_ge (by
      simpa [f, mem_closedBall, dist_eq_norm, abs_of_pos h₁] using hh)
  have pa := seg 0 1
  have pb := seg 0 I
  rw [ep, ea] at pa
  rw [ep, eb] at pb
  refine ⟨?_, E.isCompact_preimage.mpr h.compact, ?_, ?_, ?_, ?_,
    ⟨show e 0 ∈ V by rw [ep]; exact h.vp, show e 1 ∈ V by rw [ea]; exact h.va,
      show e I ∈ V by rw [eb]; exact h.vb⟩, hv.preimage e.injective.injOn,
    hu.preimage E.continuous, ?_, ?_, ?_⟩
  · rw [h.split, ← pa, ← pb, preimage_union, preimage_union,
      preimage_image_eq _ e.injective, preimage_image_eq _ e.injective]
  · intro x hx hx'
    apply e.injective
    rw [ea]
    exact h.left _ hx (pa ▸ mem_image_of_mem e hx')
  · intro x hx hx'
    apply e.injective
    rw [eb]
    exact h.right _ hx (pb ▸ mem_image_of_mem e hx')
  · intro x hx
    obtain ⟨i, hi, j, hj, hmem, hsub⟩ := h.cover _ hx
    obtain ⟨u, rfl⟩ := e.surjective i
    obtain ⟨v, rfl⟩ := e.surjective j
    exact ⟨u, hi, v, hj, (back u v) ▸ (show x ∈ e ⁻¹' segment ℝ (e u) (e v) from hmem),
      image_subset_iff.mp (by rw [seg]; exact hsub)⟩
  · intro hs
    have hh := image_subset_iff.mpr hs
    rw [seg, ea, eb] at hh
    rw [h.base hh, ← ea, ← eb, back]
  · have eq : e ⁻¹' U = e.symm '' U := by ext x; simp
    rw [eq]; exact hc.image _ E.symm.continuous.continuousOn
  · change frontier (E ⁻¹' U) = E ⁻¹' K
    rw [← E.preimage_frontier, hf]
  · intro t ht
    have ht' (x : ℂ) : e (t • x) = t • (e x - p) + p := by
      have hh := e.map_vadd (0 : ℂ) (t • x)
      have hx := e.map_vadd (0 : ℂ) x
      simp only [vadd_eq_add, add_zero, ep, map_smul] at hh hx
      rw [hh, hx, add_sub_cancel_right]
    constructor
    · change e (t : ℂ) ∉ U
      rw [show (t : ℂ) = t • (1 : ℂ) by simp [Complex.real_smul], ht', ea]
      exact ng (by rw [h.split]; exact .inr h.ca) h.pa ht
    · change e ((t : ℂ) * I) ∉ U
      rw [← Complex.real_smul, ht', eb]
      exact ng (by rw [h.split]; exact .inr h.cb) h.pb ht

private theorem Model.near (m : Model K V C U) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (wedge t ∩ U).Nonempty := by
  have hz : (0 : ℂ) ∈ frontier U := by
    rw [m.fr, m.split]; exact Or.inl (Or.inl (left_mem_segment ..))
  have hn : (0 : ℂ) ∉ C := fun h ↦ zero_ne_one (m.left 0 h (left_mem_segment ..))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp m.compact.isClosed.isOpen_compl 0 hn
  have hm : {w : ℂ | w.re + w.im < t} ∈ 𝓝 0 :=
    (isOpen_lt (continuous_re.add continuous_im) continuous_const).mem_nhds (by simpa)
  have hb := Metric.ball_mem_nhds (0 : ℂ) hr
  obtain ⟨w, ⟨hw, hwt⟩, hwU⟩ := (mem_closure_iff_nhds.mp hz.1) _ (inter_mem hb hm)
  have hnw : w ∉ K := by rw [← m.fr, m.op.frontier_eq]; exact fun h ↦ h.2 hwU
  have haux (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (hzk : z ∈ K) : 0 ≤ z.re ∧ 0 ≤ z.im := by
    rw [m.split] at hzk
    rcases hzk with (h | h) | h
    · exact ⟨(on_real.mp h).2.1, (on_real.mp h).1.ge⟩
    · exact ⟨(on_imag.mp h).1.ge, (on_imag.mp h).2.1⟩
    · exact (hball hz h).elim
  obtain ⟨d, hd, hdr⟩ := exists_between hr
  have hx : 0 ≤ w.re := by
    by_contra! hx
    have H := (convex_ball (0 : ℂ) r).inter (convex_halfSpace_lt reLm.isLinear 0)
    have sub := propagation H.isPreconnected m.op ⟨w, ⟨hw, hx⟩, hwU⟩ (by
      rw [m.fr, disjoint_left]; exact fun z h h' ↦ (not_lt.mpr (haux z h.1 h').1) h.2)
    exact (m.neg _ (neg_neg_of_pos hd)).1 (sub ⟨by simpa [abs_of_pos hd], by
      change ((-d : ℝ) : ℂ).re < 0; simpa⟩)
  have hy : 0 ≤ w.im := by
    by_contra! hy
    have H := (convex_ball (0 : ℂ) r).inter (convex_halfSpace_lt imLm.isLinear 0)
    have sub := propagation H.isPreconnected m.op ⟨w, ⟨hw, hy⟩, hwU⟩ (by
      rw [m.fr, disjoint_left]; exact fun z h h' ↦ (not_lt.mpr (haux z h.1 h').2) h.2)
    exact (m.neg _ (neg_neg_of_pos hd)).2 (sub ⟨by simpa [abs_of_pos hd], by
      change (((-d : ℝ) : ℂ) * I).im < 0; simpa⟩)
  have hw' : w.re + w.im < t := hwt
  rw [m.split] at hnw
  refine ⟨w, ⟨hx.lt_of_ne ?_, hy.lt_of_ne ?_, hw'⟩, hwU⟩
  · exact fun he ↦ hnw (.inl (.inr (on_imag.mpr ⟨he.symm, hy, by linarith⟩)))
  · exact fun he ↦ hnw (.inl (.inl (on_real.mpr ⟨he.symm, hx, by linarith⟩)))

private def height (x : ℂ) := x.re + x.im

private theorem height_comb (x y : ℂ) (t : ℝ) :
    height ((1 - t) • x + t • y) = (1 - t) * height x + t * height y := by
  simp only [height, add_re, add_im, smul_re, smul_im, smul_eq_mul]; ring

private theorem Model.clear (m : Model K V C U) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hmark : ∀ x ∈ V, 0 < x.re → 0 < x.im → t ≤ height x) : wedge t ⊆ U := by
  refine propagation (wedge_convex t).isPreconnected m.op (m.near ht ht') ?_
  rw [m.fr, m.split, disjoint_left]
  rintro x ⟨hx, hy, hxy⟩ ((h | h) | h)
  · exact hy.ne' (on_real.mp h).1
  · exact hx.ne' (on_imag.mp h).1
  obtain ⟨i, hi, j, hj, hs, hC⟩ := m.cover _ h
  have aux (u : ℂ) (hu : u ∈ V) (hsu : segment ℝ x u ⊆ C) (hle : height u ≤ height x) : False := by
    let Q := {z : ℂ | 0 < z.re ∧ 0 < z.im}
    have hQ : IsOpen Q := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const continuous_im)
    have hq : closure Q ⊆ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} :=
      closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const continuous_re).inter
          (isClosed_le continuous_const continuous_im))
    have sub : segment ℝ x u ⊆ Q := by
      refine (convex_segment _ _).isPreconnected.subset_of_closure_inter_subset hQ
        ⟨x, left_mem_segment .., hx, hy⟩ ?_
      rintro w ⟨hw, hw'⟩
      obtain ⟨ha, hb⟩ := hq hw
      have hh : w.re + w.im < 1 := by
        change height w < 1
        rw [segment_eq_image] at hw'
        obtain ⟨s, hs, rfl⟩ := hw'
        rw [height_comb]
        change height x < t at hxy
        nlinarith [hs.1]
      constructor
      · apply ha.lt_of_ne
        intro he
        have eq := m.right w (hsu hw') (on_imag.mpr ⟨he.symm, hb, by linarith⟩)
        rw [eq, I_re, I_im] at hh
        linarith
      · apply hb.lt_of_ne
        intro he
        have eq := m.left w (hsu hw') (on_real.mpr ⟨he.symm, ha, by linarith⟩)
        rw [eq, one_re, one_im] at hh
        linarith
    obtain ⟨ha, hb⟩ := sub (right_mem_segment ..)
    exact (not_lt.mpr (hmark _ hu ha hb)) (hle.trans_lt hxy)
  have hcv : Convex ℝ (segment ℝ i j) := convex_segment ..
  by_cases hle : height i ≤ height x
  · exact aux i hi.2 ((hcv.segment_subset hs (left_mem_segment ..)).trans hC) hle
  refine aux j hj.2 ((hcv.segment_subset hs (right_mem_segment ..)).trans hC) ?_
  rw [segment_eq_image] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  rw [height_comb] at hle ⊢
  rcases le_total (height i) (height j) with h | h
  · exact (hle (by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr h)])).elim
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]

private theorem Model.base_hit (m : Model K V C U) (hw : wedge 1 ⊆ U)
    (hm : ∀ z ∈ V, 0 < z.re → 0 < z.im → 1 < height z)
    {x : ℂ} (hx : x ∈ C) (hr : 0 < x.re) (hi : 0 < x.im) (hh : height x = 1) :
    segment ℝ (1 : ℂ) I ⊆ C := by
  obtain ⟨u, hu, v, hv, hs, hC⟩ := m.cover x hx
  have hcv : Convex ℝ (segment ℝ u v) := convex_segment ..
  have hle {y} (hy : y ∈ segment ℝ u v) : 1 ≤ height y := by
    by_contra! hlt
    let f (t : ℝ) := (1 - t) • x + t • y
    have hf : Continuous f := by unfold f; fun_prop
    have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (f t).re ∧ 0 < (f t).im := by
      have hg : {w : ℂ | 0 < w.re ∧ 0 < w.im} ∈ 𝓝 (f 0) :=
        ((isOpen_lt continuous_const continuous_re).inter
          (isOpen_lt continuous_const continuous_im)).mem_nhds
          (by simpa [f] using And.intro hr hi)
      exact (hf.continuousWithinAt).eventually hg
    have hevt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with _ ht ht' using ⟨ht, ht'⟩
    obtain ⟨t, hpos, ht, h₁⟩ := (ha.and hevt).exists
    have hmem : f t ∈ U := hw ⟨hpos.1, hpos.2, by
      change height (f t) < 1
      unfold f; rw [height_comb, hh]; nlinarith [show 0 < t from ht]⟩
    have hbad : f t ∈ K := by
      rw [m.split]
      exact Or.inr (hC (hcv hs hy (sub_nonneg.mpr h₁.le) ht.le (by ring)))
    rw [← m.fr, m.op.frontier_eq] at hbad
    exact hbad.2 hmem
  have hu' := hle (left_mem_segment ..)
  have hv' := hle (right_mem_segment ..)
  have hnu : u ≠ x := fun e ↦ (hm x (e ▸ hu.2) hr hi).ne hh.symm
  have hnv : v ≠ x := fun e ↦ (hm x (e ▸ hv.2) hr hi).ne hh.symm
  obtain ⟨t, ht, ht', he⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • u + t • v = x := by
    have hop := mem_openSegment_of_ne_left_right hnu hnv hs
    rw [openSegment_eq_image] at hop
    obtain ⟨t, ⟨ht, ht'⟩, he⟩ := hop
    exact ⟨t, ht, ht', he⟩
  rw [← he, height_comb] at hh
  have heu : height u = 1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hv')]
  have hev : height v = 1 := by nlinarith
  have extremes {z} (hz : z ∈ V) (he : height z = 1) : z.re ≤ 0 ∨ 1 ≤ z.re := by
    by_contra! h
    exact (hm z hz h.1 (by unfold height at he; linarith [h.2])).ne he.symm
  have hreal : (1 - t) * u.re + t * v.re = x.re := by
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using congrArg Complex.re he
  have hsp : Icc (0 : ℝ) 1 ⊆ Complex.re '' segment ℝ u v := by
    have hlt : x.re < 1 := by
      have hh' : height x = 1 := by rw [← he, height_comb, heu, hev]; ring
      unfold height at hh'; linarith
    rcases extremes hu.2 heu with hu0 | hu1 <;> rcases extremes hv.2 hev with hv0 | hv1
    · nlinarith
    · exact (Icc_subset_Icc hu0 hv1).trans (hcv.isPreconnected.intermediate_value
        (left_mem_segment ..) (right_mem_segment ..) continuous_re.continuousOn)
    · exact (Icc_subset_Icc hv0 hu1).trans (hcv.isPreconnected.intermediate_value
        (right_mem_segment ..) (left_mem_segment ..) continuous_re.continuousOn)
    · nlinarith
  intro y hy
  obtain ⟨hy₁, hy₂, hy₃⟩ := on_base.mp hy
  obtain ⟨z, hz, hz'⟩ := hsp ⟨hy₁, by linarith⟩
  have hez : height z = 1 := by
    rw [segment_eq_image] at hz
    obtain ⟨s, _, rfl⟩ := hz
    rw [height_comb, heu, hev]; ring
  have heq : z = y := Complex.ext hz' (by unfold height at hez; linarith)
  exact heq ▸ hC hz

private theorem Model.dichotomy (m : Model K V C U) : Convex ℝ U ∨
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ openSegment ℝ x y ⊆ U := by
  let S := {z ∈ V | 0 < z.re ∧ 0 < z.im ∧ height z ≤ 1}
  by_cases hs : S.Nonempty
  · have hcompact := (m.fin.subset (show S ⊆ V from fun _ h ↦ h.1)).isCompact
    obtain ⟨x, ⟨hx, hx₁, hx₂, hx₃⟩, hmin⟩ := hcompact.exists_isMinOn
      hs (show Continuous height from continuous_re.add continuous_im).continuousOn
    have hpos : 0 < height x := add_pos hx₁ hx₂
    have sub := m.clear hpos hx₃ (fun z hz h₁ h₂ ↦ by
      rcases le_total (height z) 1 with ht | ht
      · exact hmin ⟨hz, h₁, h₂, ht⟩
      · exact hx₃.trans ht)
    refine Or.inr ⟨0, m.marks.1, x, hx, ?_, ?_⟩
    · intro he; subst x; simp at hx₁
    · rw [openSegment_eq_image]
      rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
      apply sub
      simp only [smul_zero, zero_add, wedge, mem_ofPred_eq, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, height]
      exact ⟨mul_pos ht hx₁, mul_pos ht hx₂, by
        rw [← mul_add]; exact mul_lt_of_lt_one_left hpos ht'⟩
  have hm (z) (hz : z ∈ V) (h₁ : 0 < z.re) (h₂ : 0 < z.im) : 1 < height z :=
    lt_of_not_ge fun h ↦ hs ⟨z, hz, h₁, h₂, h⟩
  have hw := m.clear zero_lt_one le_rfl (fun z hz h₁ h₂ ↦ (hm z hz h₁ h₂).le)
  by_cases h : segment ℝ (1 : ℂ) I ⊆ C
  · left
    have hd : Disjoint U (frontier (wedge 1)) := by
      rw [disjoint_left]
      intro x hx hfr
      have H : closure (wedge 1) ⊆ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1} :=
        closure_minimal (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
          ((isClosed_le continuous_const continuous_re).inter
            ((isClosed_le continuous_const continuous_im).inter
              (isClosed_le (continuous_re.add continuous_im) continuous_const)))
      obtain ⟨ha, hb, hc⟩ := H hfr.1
      have hn : x ∉ wedge 1 := by rw [(wedge_open _).frontier_eq] at hfr; exact hfr.2
      have hxK : x ∈ K := by
        rw [m.split]
        rcases ha.eq_or_lt with he | ha
        · exact .inl (.inr (on_imag.mpr ⟨he.symm, hb, by linarith⟩))
        rcases hb.eq_or_lt with he | hb
        · exact .inl (.inl (on_real.mpr ⟨he.symm, ha.le, by linarith⟩))
        exact .inr (h (on_base.mpr ⟨ha.le, hb.le, hc.eq_or_lt.resolve_right
          (fun hl ↦ hn ⟨ha, hb, hl⟩)⟩))
      rw [← m.fr, m.op.frontier_eq] at hxK
      exact hxK.2 hx
    obtain ⟨x, hx, hu⟩ := m.near zero_lt_one le_rfl
    have eq := Subset.antisymm (propagation m.conn (wedge_open 1) ⟨x, hu, hx⟩ hd) hw
    rw [eq]; exact wedge_convex _
  · have hne : (1 : ℂ) ≠ I := fun he ↦ by simpa using congrArg Complex.re he
    refine Or.inr ⟨1, m.marks.2.1, I, m.marks.2.2, hne, ?_⟩
    intro x hx
    rw [openSegment_eq_image] at hx
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hx
    let x := (1 - t) • (1 : ℂ) + t • I
    have hx : 0 < x.re := by simp [x, ht']
    have hy : 0 < x.im := by simp [x, ht]
    have hh : height x = 1 := by simp [height, x]
    have hcl : x ∈ closure U := by
      have sub : openSegment ℝ (0 : ℂ) x ⊆ wedge 1 := by
        rw [openSegment_eq_image]
        rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
        refine ⟨by simpa using mul_pos hu hx, by simpa using mul_pos hu hy, ?_⟩
        change height _ < _
        rw [height_comb, hh]; simpa [height]
      exact closure_mono (sub.trans hw) (by rw [closure_openSegment]; exact right_mem_segment ..)
    by_contra hn
    have hK : x ∈ K := by rw [← m.fr, m.op.frontier_eq]; exact ⟨hcl, hn⟩
    rw [m.split] at hK
    rcases hK with (ha | hb) | hc
    · exact hy.ne' (on_real.mp ha).1
    · exact hx.ne' (on_imag.mp hb).1
    · exact h (m.base_hit hw hm hc hx hy hh)

public theorem Corner.diagonal (h : Corner K V C p a b) (hv : V.Finite)
    (hu : IsOpen U) (hc : IsPreconnected U) (hf : frontier U = K) (hb : Bornology.IsBounded U) :
    Convex ℝ U ∨ ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ openSegment ℝ x y ⊆ U := by
  obtain ⟨e, ep, ea, eb⟩ := h.frame
  rcases (h.model hv hu hc hf hb ep ea eb).dichotomy with hconv | ⟨x, hx, y, hy, hne, hseg⟩
  · left
    have he : Convex ℝ (e '' (e ⁻¹' U)) := hconv.affine_image e.toAffineMap
    rwa [image_preimage_eq _ e.surjective] at he
  · refine Or.inr ⟨e x, hx, e y, hy, e.injective.ne hne, ?_⟩
    have he : e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
      image_openSegment ℝ e.toAffineMap x y
    rw [← he]
    exact image_subset_iff.mpr hseg

end MathlibExt.Geometry.PlanarFilling
