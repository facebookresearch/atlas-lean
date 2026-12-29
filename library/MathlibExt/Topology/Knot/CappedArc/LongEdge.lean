/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Height
public import MathlibExt.Topology.Knot.CappedArc.Parameters
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Replacing the short complementary arc

For a good pair on the long edge the closing path and the missing arc have
a common strict projection. Interpolate them in a small ball. The same
projection separates them from the nearby ends of the retained arc, and
the uniform distance estimate separates them from the rest.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace
open AffineMap

/-- A strict projection common to two arcs stays strict under interpolation
at any fraction in `[0,1]`, by `lineMap_strict_mono_endpoints`. -/
theorem interpolate_strict {u v : ℝ → R3} {L : R3 →L[ℝ] ℝ} {I : Set ℝ}
    (hu : StrictMonoOn (L ∘ u) I) (hv : StrictMonoOn (L ∘ v) I)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (L ∘ fun x => lineMap (u x) (v x) r) I := by
  intro x hx y hy e
  simpa only [Function.comp_apply, lineMap_apply_module, map_add, map_smul] using
    lineMap_strict_mono_endpoints (hu hx hy e) (hv hx hy e) hr.1 hr.2

namespace Scales

variable {f : ℝ → R3} (s : Scales f) (p : ℝ × ℝ)

private def gapClock (x : ℝ) := lineMap (s.forward p.1 + 1) (s.backward p.2) x

private def replaceGap (r t : ℝ) :=
  lineMap (s.closing p t) (f (s.gapClock p t)) r

private def axis : R3 →L[ℝ] ℝ := innerSL ℝ (f p.2 - f p.1)

variable {s p}

/-- For a good pair the reversed gap parameter is strictly decreasing by
`lineMap_lt_lineMap_iff_of_lt` applied after reversing the segment. -/
private theorem gap_anti (h : p ∈ s.pairs) : StrictAnti (s.gapClock p) := by
  have g : s.Good p.1 p.2 := h
  intro x y e
  unfold gapClock
  rw [← lineMap_apply_one_sub, ← lineMap_apply_one_sub (s.backward p.2)]
  exact (lineMap_lt_lineMap_iff_of_lt (sub_lt_sub_left e (1 : ℝ))).mpr
    (by linarith [g.short, (s.backward_mem p.2).2, (s.forward_mem p.1).1])

private theorem gap_mem (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s.gapClock p t ∈ Icc (p.2 - 2 * s.δ) (p.2 + 2 * s.δ) := by
  have hl := (gap_anti h).antitone ht.1
  have hr := (gap_anti h).antitone ht.2
  rw [show s.gapClock p 0 = s.forward p.1 + 1 by simp [gapClock]] at hl
  rw [show s.gapClock p 1 = s.backward p.2 by simp [gapClock]] at hr
  constructor <;> linarith [(s.forward_mem p.1).2, (s.backward_mem p.2).1, s.pos]

private theorem gap_deriv (he : p.2 = p.1 + 1 - s.δ)
    (t) (ht : t ∈ Icc (p.2 - s.η) (p.2 + s.η)) :
    0 < (-axis (f := f) p) (deriv f t) := by
  have hw := s.chord (a := p.2) (b := p.1 + 1) (t := t) (by linarith [s.pos])
    (by linarith [ht.2, s.window_pos]) (by linarith [ht.1, s.gap, s.pos])
  rw [s.loop.periodic] at hw
  simp only [axis, neg_apply, innerSL_apply_apply]
  rw [← inner_neg_left, neg_sub, real_inner_comm]
  exact hw

private theorem gap_window (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s.gapClock p t ∈ Icc (p.2 - s.η) (p.2 + s.η) := by
  obtain ⟨hl, hr⟩ := gap_mem h he ht
  constructor <;> linarith [s.gap, s.pos]

private theorem gap_strict (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ)
    (r) (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (axis (f := f) p ∘ s.replaceGap p r) (Icc 0 1) := by
  apply interpolate_strict (v := f ∘ s.gapClock p) (closing_strict h) _ hr
  intro x hx y hy e
  exact lt_of_neg_lt_neg (strictMono_projection (convex_Icc _ _) s.loop.smooth
    (gap_deriv he) (gap_window h he hy) (gap_window h he hx) (gap_anti h e))

private theorem gap_ball (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ)
    {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    dist (s.replaceGap p r t) (f p.2) < s.D := by
  have hm {x} (hx : x ∈ Icc (p.2 - 2 * s.δ) (p.2 + 2 * s.δ)) :
      f x ∈ Metric.ball (f p.2) s.D := by
    rw [Metric.mem_ball, dist_comm]
    exact s.close _ _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  have hk := convex_ball (f p.2) s.D
  apply hk.lineMap_mem (closing_mem hk h _ _ _ _ ht) (hm (gap_mem h he ht)) hr
  · rw [← s.loop.periodic p.1]
    apply hm
    constructor <;> linarith [s.pos]
  · apply hm
    constructor <;> linarith [s.pos]
  · simpa [gapClock, s.loop.periodic _] using hm (gap_mem h he (left_mem_Icc.mpr zero_le_one))
  · simpa [gapClock] using hm (gap_mem h he (right_mem_Icc.mpr zero_le_one))


private theorem gap_start (s : Scales f) (p r) : s.arc p 0 = s.replaceGap p r 0 := by
  simp [replaceGap, gapClock, s.loop.periodic _, closing]

private theorem gap_finish (s : Scales f) (p r) : s.arc p 1 = s.replaceGap p r 1 := by
  simp [replaceGap, gapClock, closing]

private theorem gap_paired (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ)
    (r) (hr : r ∈ Icc (0 : ℝ) 1) : Paired (s.arc p) (s.replaceGap p r) := by
  have hm := gap_strict h he r hr
  refine ⟨s.gap_start p r, s.gap_finish p r, arc_inj h, ?_, ?_⟩
  · intro x hx y hy e
    apply hm.injOn hx hy
    simp only [Function.comp_apply, e]
  intro x hx y hy e
  rcases hy.1.eq_or_lt with rfl | hl
  · exact Or.inl ⟨arc_inj h hx (by simp) (e.trans (s.gap_start p r).symm), rfl⟩
  rcases hy.2.eq_or_lt with rfl | hr'
  · exact Or.inr ⟨arc_inj h hx (by simp) (e.trans (s.gap_finish p r).symm), rfl⟩
  exfalso
  have ha := (clock_strict h).monotone hx.1
  have hb := (clock_strict h).monotone hx.2
  have hw := (strictMono_projection (convex_Icc _ _) s.loop.smooth (gap_deriv he)).monotoneOn
  have h₀ : s.clock p 0 + 1 ∈ Icc (p.2 - s.η) (p.2 + s.η) := by
    simpa [gapClock] using gap_window h he (left_mem_Icc.mpr zero_le_one)
  have h₁ : s.clock p 1 ∈ Icc (p.2 - s.η) (p.2 + s.η) := by
    simpa [gapClock] using gap_window h he (right_mem_Icc.mpr zero_le_one)
  by_cases hA : s.clock p x + 1 ≤ p.2 + s.η
  · have hu := hw h₀ ⟨by linarith [h₀.1], hA⟩ (add_le_add_left ha 1)
    simp only [Function.comp_apply, neg_apply, s.loop.periodic _, neg_le_neg_iff] at hu
    have hv := hm (left_mem_Icc.mpr zero_le_one) hy hl
    rw [Function.comp_apply, Function.comp_apply, ← e, ← s.gap_start] at hv
    exact hv.not_ge hu
  by_cases hB : p.2 - s.η ≤ s.clock p x
  · have hu := hw ⟨hB, hb.trans h₁.2⟩ h₁ hb
    simp only [Function.comp_apply, neg_apply, neg_le_neg_iff] at hu
    have hv := hm hy (right_mem_Icc.mpr zero_le_one) hr'
    rw [Function.comp_apply, Function.comp_apply, ← e, ← s.gap_finish] at hv
    exact hv.not_ge hu
  have hd := gap_ball h he hy hr
  rw [← e, arc] at hd
  linarith [s.far (s.clock p x) p.2 (by linarith) (by linarith), s.diameter, s.radius]

private theorem replacement_rise (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ)
    (r t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Rising (Icc 0 1) (s.replaceGap p) r (Icc 0 1) t (axis (f := f) p) := by
  apply Rising.of_strictMono _ (gap_strict h he)
  have hc : Continuous (s.gapClock p) := lineMap_continuous
  have ca : ContinuousWithinAt (fun z : ℝ × ℝ => s.closing p z.2)
      (Icc 0 1 ×ˢ Icc 0 1) (r, t) :=
    (closing_cont h t ht).comp continuousWithinAt_snd fun _ hx => hx.2
  have cb := (s.loop.smooth.continuous.comp (hc.comp (continuous_snd (X := ℝ))))
  unfold Function.uncurry replaceGap
  simp only [lineMap_apply_module']
  exact (continuousWithinAt_fst.smul (cb.continuousWithinAt.sub ca)).add ca

private theorem gap_family (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ) :
    ArcFamily (Icc 0 1) (fun _ => s.arc p) (s.replaceGap p) := by
  refine ⟨gap_paired h he, ?_, ?_, ?_⟩
  · intro r _ t ht
    obtain ⟨L, hL⟩ := s.family.first p h t ht
    exact ⟨L, hL.fixed h _ _⟩
  · exact fun r _ t ht => ⟨_, replacement_rise h he r t (Ioo_subset_Icc_self ht)⟩
  intro r _ t ht
  refine ⟨-axis (f := f) p, (arc_rise h ?_).fixed h _ _, ?_⟩
  · rcases ht with rfl | rfl
    · rw [clock_zero, ← show deriv f (s.forward p.1 + 1) = deriv f (s.forward p.1) by
        rw [← deriv_comp_add_const, show (fun t => f (t + 1)) = f from funext s.loop.periodic]]
      apply gap_deriv he
      simpa [gapClock] using gap_window h he (left_mem_Icc.mpr zero_le_one)
    · rw [clock_one]
      apply gap_deriv he
      simpa [gapClock] using gap_window h he (right_mem_Icc.mpr zero_le_one)
  · rw [neg_neg]
    exact replacement_rise h he r t (by rcases ht with rfl | rfl <;> simp)

/-- For a good pair at the longest allowed separation, the capped loop
and original loop have the same eventual rounded comparison. -/
theorem long_edge (h : p ∈ s.pairs) (he : p.2 = p.1 + 1 - s.δ) (g : ℝ → R3) :
    RoundedTo (s.capped p) g ↔ RoundedTo f g := by
  have e := (gap_family h he).compare isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) g
  rw [show s.replaceGap p 0 = s.closing p by ext1 t; simp [replaceGap]] at e
  refine e.trans (tour_iff s.loop.loop s.loop.localRise
    (a := s.clock p) lineMap_continuous.continuousOn
    (b := s.gapClock p) ?_ ((clock_strict h).strictMonoOn _)
    ((gap_anti h).strictAntiOn _)
    (by simp [gapClock]) (by simp [gapClock]) (fun _ _ => rfl) ?_ g)
  · exact lineMap_continuous.continuousOn
  · intro t _
    simp [replaceGap]

end Scales

end MathlibExt.Topology.Knot.CappedArc
