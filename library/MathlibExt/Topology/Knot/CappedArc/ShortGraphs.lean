/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Height
public import MathlibExt.Topology.Knot.CappedArc.Parameters

/-!
# Two graphs at the short edge

For a good pair at the shortest gap, parametrize the arcs by their common
linear height. Near either end there is a projection strictly increasing
on the first arc and strictly decreasing on the second. These properties
survive the change of parameter.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace

/-- A continuous strictly increasing change of speed on the closed unit interval
that fixes the endpoints. -/
structure Speed (a : ℝ → ℝ) : Prop where
  cont : ContinuousOn a (Icc 0 1)
  mono : StrictMonoOn a (Icc 0 1)
  start : a 0 = 0
  finish : a 1 = 1

variable {a b : ℝ → ℝ} {u v : ℝ → R3} {H : R3 →L[ℝ] ℝ}

private theorem Speed.maps (ha : Speed a) : MapsTo a (Icc 0 1) (Icc 0 1) := by
  intro x hx
  constructor
  · exact ha.start ▸ ha.mono.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1
  · exact ha.finish ▸ ha.mono.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2

private theorem Speed.interior (ha : Speed a) : MapsTo a (Ioo 0 1) (Ioo 0 1) := by
  intro x hx
  have ht := Ioo_subset_Icc_self hx
  constructor
  · simpa [ha.start] using ha.mono (left_mem_Icc.mpr zero_le_one) ht hx.1
  · simpa [ha.finish] using ha.mono ht (right_mem_Icc.mpr zero_le_one) hx.2

/-- Use `ContinuousOn.surjOn_Icc` and `Continuous.isClosedEmbedding` to
invert a continuous strictly increasing height on the unit interval,
assuming the height increases by one. -/
theorem exists_speed (hc : ContinuousOn a (Icc 0 1)) (hm : StrictMonoOn a (Icc 0 1))
    (he : a 1 = a 0 + 1) :
    ∃ b, Speed b ∧ ∀ t ∈ Icc (0 : ℝ) 1, a (b t) = a 0 + t := by
  let I := Icc (0 : ℝ) 1
  have ex (t : ℝ) : ∃ x : I, t ∈ I → a x = a 0 + t := by
    by_cases ht : t ∈ I
    · obtain ⟨x, hx, e⟩ := hc.surjOn_Icc (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) (show a 0 + t ∈ Icc (a 0) (a 1) from
          ⟨le_add_of_nonneg_right ht.1, by rw [he]; gcongr; exact ht.2⟩)
      exact ⟨⟨x, hx⟩, fun _ => e⟩
    · exact ⟨⟨0, by simp [I]⟩, fun h => (ht h).elim⟩
  choose w hw using ex
  have h : _root_.Topology.IsClosedEmbedding (I.domRestrict a) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
      (fun x y e => Subtype.ext (hm.injOn x.2 y.2 e))
  have cw : ContinuousOn w I := by
    apply h.isInducing.continuousOn_iff.mpr
    exact (continuousOn_const.add continuousOn_id).congr hw
  refine ⟨fun t => w t, ⟨continuous_subtype_val.comp_continuousOn cw, ?_, ?_, ?_⟩, hw⟩
  · intro x hx y hy e
    exact (hm.lt_iff_lt (w x).2 (w y).2).mp (by rw [hw x hx, hw y hy]; linarith)
  · exact hm.injOn (w 0).2 (by simp) (by rw [hw 0 (by simp [I]), add_zero])
  · exact hm.injOn (w 1).2 (by simp) (by rw [hw 1 (by simp [I]), he])

/-- Two continuous arcs on `[0,1]` with common endpoints and height
`H (u 0) + t` at parameter `t`. They are disjoint at each interior height
and have opposite strict projections near each end. -/
structure Graphs (H : R3 →L[ℝ] ℝ) (u v : ℝ → R3) : Prop where
  first : ContinuousOn u (Icc 0 1)
  second : ContinuousOn v (Icc 0 1)
  start : u 0 = v 0
  finish : u 1 = v 1
  height : ∀ t ∈ Icc (0 : ℝ) 1, H (u t) = H (u 0) + t ∧ H (v t) = H (u 0) + t
  separate : ∀ t ∈ Ioo (0 : ℝ) 1, u t ≠ v t
  ends : ∀ x : ℝ, x = 0 ∨ x = 1 → ∃ L : R3 →L[ℝ] ℝ, ∃ U ∈ 𝓝 x,
    StrictMonoOn (L ∘ u) (Icc 0 1 ∩ U) ∧ StrictMonoOn ((-L) ∘ v) (Icc 0 1 ∩ U)

/-- Suppose `u, v` are paired arcs whose tour is a continuous simple loop of period one. At each
time assume some continuous linear projection increases strictly along the tour on a
neighborhood of that time. Suppose `a, b` are continuous and strictly increasing on `[0, 1]` and
fix both endpoints. For any `g`, all sufficiently fine roundings of the tour of `u ∘ a, v ∘ b`
admit smooth ambient isotopies to `g` pointwise if and only if those of the original tour do. -/
theorem Speed.tour_iff (ha : Speed a) (hb : Speed b) (hp : Paired u v)
    (hl : Loop (tour u v)) (hr : LocalRise (tour u v)) (g : ℝ → R3) :
    RoundedTo (tour (u ∘ a) (v ∘ b)) g ↔ RoundedTo (tour u v) g := by
  refine CappedArc.tour_iff hl hr (a := fun t => a t / 2) (b := fun t => 1 - b t / 2)
    (ha.cont.div_const _) (continuousOn_const.sub (hb.cont.div_const _)) ?_ ?_
    (by simp [ha.start, hb.start]) (by norm_num [ha.finish, hb.finish]) ?_ ?_ g
  · exact fun x hx y hy e => by dsimp; linarith [ha.mono hx hy e]
  · exact fun x hx y hy e => by dsimp; linarith [hb.mono hx hy e]
  · intro t ht
    obtain ⟨l,r⟩ := ha.maps ht
    rw [tour_left _ _ (by constructor <;> linarith : a t / 2 ∈ Icc (0 : ℝ) (1 / 2)),
      show 2 * (a t / 2) = a t by ring]
    rfl
  · intro t ht
    obtain ⟨l,r⟩ := hb.maps ht
    rw [hp.tour_right (by constructor <;> linarith : 1 - b t / 2 ∈ Icc (1 / 2 : ℝ) 1),
      show 2 - 2 * (1 - b t / 2) = b t by ring]
    rfl

private theorem reparam_end {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ → R3}
    {p : ℝ × ℝ} {x : ℝ} (hp : p ∈ S) (hx : x = 0 ∨ x = 1)
    (ha : Speed a) (h : Rising S F p (Icc 0 1) x H) :
    ∃ U ∈ 𝓝 x, StrictMonoOn (H ∘ (F p ∘ a)) (Icc 0 1 ∩ U) := by
  obtain ⟨V, hv, hm⟩ := h.inc
  have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
  have e : a x = x := by
    rcases hx with rfl | rfl
    · exact ha.start
    · exact ha.finish
  obtain ⟨U, hu, hk⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((ha.cont x hx').preimage_mem_nhdsWithin (by rw [e]; exact hv))
  exact ⟨U, hu, (mem_of_mem_nhdsWithin hp hm).comp (ha.mono.mono inter_subset_left)
    fun _ ht => ⟨ha.maps ht.1, hk ⟨ht.2, ht.1⟩⟩⟩

namespace Scales

variable {f : ℝ → R3} {s : Scales f} {p : ℝ × ℝ}

private theorem short_strict (h : p ∈ s.pairs) (he : p.2 = p.1 + s.δ) :
    StrictMonoOn (innerSL ℝ (f p.2 - f p.1) ∘ s.arc p) (Icc 0 1) := by
  have g : s.Good p.1 p.2 := h
  have hm : StrictMonoOn (innerSL ℝ (f p.2 - f p.1) ∘ f) (Icc p.1 p.2) := by
    apply strictMono_projection (convex_Icc _ _) s.loop.smooth
    intro x hx
    rw [innerSL_apply_apply, real_inner_comm]
    exact s.chord g.lt (by linarith [hx.2, s.gap, s.pos]) (by linarith [hx.1, s.gap, s.pos])
  apply hm.comp ((clock_strict h).strictMonoOn _)
  intro t ht
  have ha := (clock_strict h).monotone ht.1
  have hb := (clock_strict h).monotone ht.2
  rw [clock_zero] at ha
  rw [clock_one] at hb
  exact ⟨(s.forward_mem _).1.le.trans ha, hb.trans (s.backward_mem _).2.le⟩

/-- For a good pair at the shortest allowed separation, parametrize the
retained and closing arcs as two graphs by increasing changes of speed. -/
theorem short_graphs (h : p ∈ s.pairs) (he : p.2 = p.1 + s.δ) :
    ∃ H a b, Speed a ∧ Speed b ∧ Graphs H (s.arc p ∘ a) (s.closing p ∘ b) := by
  let L := innerSL ℝ (f p.2 - f p.1)
  let D := L (s.closing p 1) - L (s.closing p 0)
  have hd : 0 < D := sub_pos.mpr (closing_strict h (by simp) (by simp) zero_lt_one)
  let H := D⁻¹ • L
  have endv : H (s.closing p 1) = H (s.closing p 0) + 1 := by
    simp only [H, smul_apply, smul_eq_mul]
    rw [← sub_eq_iff_eq_add', ← mul_sub]
    exact inv_mul_cancel₀ hd.ne'
  have lift {w : ℝ → R3} (hw : StrictMonoOn (L ∘ w) (Icc 0 1)) :
      StrictMonoOn (H ∘ w) (Icc 0 1) :=
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (hw hx hy hxy) (inv_pos.mpr hd)
  obtain ⟨a, ha, ea⟩ := exists_speed
    (H.continuous.comp (s.arc_cont p)).continuousOn (lift (short_strict h he))
    (by simpa using endv)
  obtain ⟨b, hb, eb⟩ := exists_speed
    (H.continuous.comp_continuousOn (closing_cont h)) (lift (closing_strict h)) endv
  refine ⟨H, a, b, ha, hb, (s.arc_cont p).comp_continuousOn ha.cont,
    (closing_cont h).comp hb.cont hb.maps, by simp [ha.start, hb.start],
    by simp [ha.finish, hb.finish], ?_, ?_, ?_⟩
  · intro t ht
    simpa [ha.start] using And.intro (ea t ht) (eb t ht)
  · intro t ht e
    have hi := ha.interior ht
    rcases (paired h).cross _ (Ioo_subset_Icc_self hi) _
        (Ioo_subset_Icc_self (hb.interior ht)) e with k | k
    · exact hi.1.ne' k.1
    · exact hi.2.ne k.1
  · intro x hx
    obtain ⟨P, hu, hv⟩ := s.family.ends p h x hx
    obtain ⟨U, hU, eu⟩ := reparam_end h hx ha hu
    obtain ⟨V, hV, ev⟩ := reparam_end h hx hb hv
    exact ⟨P, U ∩ V, inter_mem hU hV, eu.mono (fun _ ht => ⟨ht.1, ht.2.1⟩),
      ev.mono (fun _ ht => ⟨ht.1, ht.2.2⟩)⟩

end Scales

end MathlibExt.Topology.Knot.CappedArc
