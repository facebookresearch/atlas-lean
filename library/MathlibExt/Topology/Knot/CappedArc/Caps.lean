/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.BadPairs
public import MathlibExt.Topology.Knot.CappedArc.Polyline
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Closing an arc inside the endpoint balls

For a good pair, the retained arc follows the curve between the two exits.
The closing path joins those exits through the two cut points on the chord.
Its first and last open segments lie in the open balls, while the retained
arc stays outside both. The three segments have strictly increasing
projection along the chord, so the closing path is injective.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace
open AffineMap

namespace Scales

variable {f : ℝ → R3} (s : Scales f)

/-- Point on the ray from `f a` toward `f b` at the cutoff distance `ρ` when
the points are distinct, and `f a` when they coincide. -/
def tip (a b : ℝ) : R3 := lineMap (f a) (f b) (s.ρ / dist (f a) (f b))

/-- Affine parametrization between the two exit parameters. -/
def clock (p : ℝ × ℝ) (t : ℝ) := lineMap (s.forward p.1) (s.backward p.2) t

/-- Traverse the retained part of the loop between the exits, using `clock`. -/
def arc (p : ℝ × ℝ) (t : ℝ) := f (s.clock p t)

/-- From the first exit to the second via the two chord cuts, in three
straight segments on equal thirds of `[0,1]`. -/
def closing (p : ℝ × ℝ) :=
  poly (f (s.forward p.1)) (s.tip p.1 p.2) (s.tip p.2 p.1) (f (s.backward p.2))

/-- Follow the retained arc, then the reverse of the closing path. -/
def capped (p : ℝ × ℝ) := tour (s.arc p) (s.closing p)

private theorem tip_dist {a b : ℝ} (h : f a ≠ f b) : dist (s.tip a b) (f a) = s.ρ := by
  have hp := dist_pos.mpr h
  rw [tip, dist_lineMap_left, Real.norm_of_nonneg (div_nonneg s.radius.le hp.le),
    div_mul_cancel₀ _ hp.ne']

/-- For scales `s`, if `f a` and `f b` are at least `4 * s.ρ` apart, `s.tip a b` lies on the
segment from `f a` to `f b`. -/
theorem tip_mem {a b : ℝ} (h : 4 * s.ρ ≤ dist (f a) (f b)) :
    s.tip a b ∈ segment ℝ (f a) (f b) := by
  have hp : 0 < dist (f a) (f b) := by linarith [s.radius]
  exact lineMap_mem_segment ℝ (t := s.ρ / dist (f a) (f b)) _ _
    ⟨div_nonneg s.radius.le hp.le, (div_le_one hp).mpr (by linarith [s.radius])⟩

private theorem tip_gap {a b : ℝ} (h : 4 * s.ρ ≤ dist (f a) (f b)) :
    dist (s.tip a b) (s.tip b a) = dist (f a) (f b) - 2 * s.ρ := by
  have hp : 0 < dist (f a) (f b) := by linarith [s.radius]
  have he : s.ρ / dist (f a) (f b) ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith [s.radius])
  rw [tip, tip, dist_comm (f b), ← lineMap_apply_one_sub (f a) (f b),
    dist_lineMap_lineMap,
    Real.dist_eq, abs_of_nonpos (by linarith)]
  field_simp
  ring

private theorem tip_projection {a b : ℝ} (h : 4 * s.ρ ≤ dist (f a) (f b)) :
    ⟪s.tip a b - f a, s.tip a b⟫ < ⟪s.tip a b - f a, s.tip b a⟫ := by
  have hp : 0 < dist (f a) (f b) := by linarith [s.radius]
  have he : s.ρ / dist (f a) (f b) < 1 / 2 := (div_lt_iff₀ hp).mpr (by linarith [s.radius])
  rw [← sub_pos, ← inner_sub_right, tip, tip, dist_comm (f b), ← lineMap_apply_one_sub (f a) (f b),
    lineMap_apply_module', lineMap_apply_module', add_sub_cancel_right, add_sub_add_right_eq_sub,
    ← sub_smul, real_inner_smul_left, inner_smul_right]
  exact mul_pos (div_pos s.radius hp) (mul_pos (by linarith)
    (real_inner_self_pos.mpr (sub_ne_zero.mpr (dist_pos.mp hp).symm)))

private theorem radial_lt {x y z : R3} (h : dist y x = dist z x) (hne : y ≠ z) :
    ⟪z - x, y⟫ < ⟪z - x, z⟫ := by
  have hd : 0 < ‖(z - x) - (y - x)‖ ^ 2 := by
    rw [sub_sub_sub_cancel_right]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [norm_sub_sq_real, h] at hd
  rw [← sub_pos, ← inner_sub_right, show z - y = (z - x) - (y - x) by abel,
    inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

variable {s} {p : ℝ × ℝ} {a b : ℝ}

private theorem Good.ne (h : s.Good a b) : f a ≠ f b := s.loop.simple a b h.lt h.short

/-- For a good pair `(a, b)` at scales `s`, the distance from `f b` to `f a` is at least
`4 * s.ρ`. -/
theorem Good.gap_rev (h : s.Good a b) : 4 * s.ρ ≤ dist (f b) (f a) := by
  rw [dist_comm]
  exact h.separated

private theorem Good.different (h : s.Good a b) : s.tip a b ≠ s.tip b a := by
  apply dist_pos.mp
  rw [s.tip_gap h.separated]
  linarith [h.separated, s.radius]

private theorem Good.left_ne (h : s.Good a b) : f (s.forward a) ≠ s.tip a b := by
  intro e
  apply h.clear _ (left_mem_Icc.mpr (s.cuts_lt h.lo).le)
  rw [e]
  exact s.tip_mem h.separated

private theorem Good.right_ne (h : s.Good a b) : s.tip b a ≠ f (s.backward b) := by
  intro e
  apply h.clear _ (right_mem_Icc.mpr (s.cuts_lt h.lo).le)
  rw [← e, segment_symm]
  exact s.tip_mem h.gap_rev

/-- For a good pair the exit parameters are ordered, so
`lineMap_lt_lineMap_iff_of_lt` makes the affine parameter strictly increasing. -/
theorem clock_strict (h : p ∈ s.pairs) : StrictMono (s.clock p) :=
  fun _ _ e => (lineMap_lt_lineMap_iff_of_lt e).mpr
    (s.cuts_lt (show s.Good p.1 p.2 from h).lo)

/-- For any scales `s` and pair `p`, the clock starts at the forward exit from `p.1`. -/
@[simp] theorem clock_zero (s : Scales f) (p) : s.clock p 0 = s.forward p.1 := by simp [clock]
/-- For any scales `s` and pair `p`, the clock ends at the backward exit from `p.2`. -/
@[simp] theorem clock_one (s : Scales f) (p) : s.clock p 1 = s.backward p.2 := by simp [clock]

/-- For a good pair `p` at scales `s`, the trimmed arc is injective on `[0, 1]`. -/
theorem arc_inj (h : p ∈ s.pairs) : InjOn (s.arc p) (Icc 0 1) := by
  have good : s.Good p.1 p.2 := h
  have hi : InjOn f (Icc (s.forward p.1) (s.backward p.2)) := by
    intro x hx y hy e
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact (s.loop.simple _ _ hxy (by
        linarith [hx.1, hy.2, (s.forward_mem p.1).1, (s.backward_mem p.2).2, good.short]) e).elim
    · exact hxy
    · exact (s.loop.simple _ _ hxy (by
        linarith [hy.1, hx.2, (s.forward_mem p.1).1, (s.backward_mem p.2).2, good.short])
        e.symm).elim
  exact hi.comp (clock_strict h).injective.injOn fun _ hx =>
    (convex_Icc _ _).lineMap_mem (left_mem_Icc.mpr (s.cuts_lt good.lo).le)
      (right_mem_Icc.mpr (s.cuts_lt good.lo).le) hx

private theorem tip_height (a b : ℝ) {y z : R3}
    (hl : ⟪s.tip a b - f a, y⟫ < ⟪s.tip a b - f a, z⟫) :
    ⟪f b - f a, y⟫ < ⟪f b - f a, z⟫ := by
  rw [tip, lineMap_apply_module', add_sub_cancel_right, real_inner_smul_left,
    real_inner_smul_left] at hl
  exact lt_of_mul_lt_mul_left hl (div_nonneg s.radius.le dist_nonneg)

/-- For a good pair `p` at scales `s`, the inner product with `f p.2 - f p.1` increases strictly
along the closing path on `[0, 1]`. -/
theorem closing_strict (h : p ∈ s.pairs) :
    StrictMonoOn (innerSL ℝ (f p.2 - f p.1) ∘ s.closing p) (Icc 0 1) := by
  have g : s.Good p.1 p.2 := h
  apply poly.strictMono
  · exact tip_height p.1 p.2
      (radial_lt ((s.forward_dist _).trans (s.tip_dist g.ne).symm) g.left_ne)
  · exact tip_height p.1 p.2 (s.tip_projection g.separated)
  · have e := tip_height p.2 p.1
      (radial_lt ((s.backward_dist _).trans (s.tip_dist g.ne.symm).symm) g.right_ne.symm)
    rw [← neg_sub (f p.2) (f p.1), inner_neg_left, inner_neg_left, neg_lt_neg_iff] at e
    exact e

private theorem classify (h : p ∈ s.pairs) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t < 1 / 3 ∧ dist (s.closing p t) (f p.1) < s.ρ) ∨
    (t ∈ Icc (1 / 3 : ℝ) (2 / 3) ∧
      s.closing p t ∈ segment ℝ (s.tip p.1 p.2) (s.tip p.2 p.1)) ∨
    (2 / 3 < t ∧ dist (s.closing p t) (f p.2) < s.ρ) := by
  have g : s.Good p.1 p.2 := h
  unfold closing
  rcases lt_or_ge t (1 / 3) with e | e
  · refine Or.inl ⟨e, ?_⟩
    rw [poly.left _ _ _ _ e.le]
    exact openSegment_subset_ball_of_ne (Metric.mem_closedBall.mpr (s.forward_dist p.1).le)
      (Metric.mem_closedBall.mpr (s.tip_dist g.ne).le) g.left_ne
      (lineMap_mem_openSegment ℝ _ _ (by constructor <;> linarith [ht.1]))
  rcases le_or_gt t (2 / 3) with e' | e'
  · refine Or.inr (Or.inl ⟨⟨e, e'⟩, ?_⟩)
    rw [poly.middle _ _ _ _ ⟨e, e'⟩]
    exact lineMap_mem_segment ℝ _ _ (by constructor <;> linarith)
  · refine Or.inr (Or.inr ⟨e', ?_⟩)
    rw [poly.right _ _ _ _ e'.le]
    exact openSegment_subset_ball_of_ne (Metric.mem_closedBall.mpr (s.tip_dist g.ne.symm).le)
      (Metric.mem_closedBall.mpr (s.backward_dist p.2).le) g.right_ne
      (lineMap_mem_openSegment ℝ _ _ (by constructor <;> linarith [ht.2]))

/-- For any scales `s` and pair `p`, the arc and its closing path agree at time zero. -/
@[simp] theorem arc_zero (s : Scales f) (p) : s.arc p 0 = s.closing p 0 := by
  simp [arc, closing]

/-- For any scales `s` and pair `p`, the arc and its closing path agree at time one. -/
@[simp] theorem arc_one (s : Scales f) (p) : s.arc p 1 = s.closing p 1 := by
  simp [arc, closing]

private theorem cross (h : p ∈ s.pairs) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (e : s.arc p x = s.closing p y) :
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
  rcases hy.1.eq_or_lt with rfl | hy₁
  · exact Or.inl ⟨arc_inj h hx (by simp) (e.trans (s.arc_zero p).symm), rfl⟩
  rcases hy.2.eq_or_lt with rfl | hy₂
  · exact Or.inr ⟨arc_inj h hx (by simp) (e.trans (s.arc_one p).symm), rfl⟩
  have g : s.Good p.1 p.2 := h
  have ha : s.clock p x ∈ Icc (s.forward p.1) (s.backward p.2) :=
    (convex_Icc _ _).lineMap_mem (left_mem_Icc.mpr (s.cuts_lt g.lo).le)
      (right_mem_Icc.mpr (s.cuts_lt g.lo).le) hx
  exfalso
  rcases classify h ⟨hy₁, hy₂⟩ with ⟨_, hl⟩ | ⟨_, hm⟩ | ⟨_, hr⟩
  · rw [← e] at hl
    exact hl.not_ge (g.outside ha).1
  · rw [← e] at hm
    exact g.clear _ ha ((convex_segment _ _).segment_subset (s.tip_mem g.separated)
      (by rw [segment_symm]; exact s.tip_mem g.gap_rev) hm)
  · rw [← e] at hr
    exact hr.not_ge (g.outside ha).2

/-- For a good pair `p` at scales `s`, the arc and its closing path are injective on `[0, 1]`
and meet precisely at their matching endpoints. -/
theorem paired (h : p ∈ s.pairs) : Paired (s.arc p) (s.closing p) := by
  refine ⟨s.arc_zero p, s.arc_one p, arc_inj h, ?_, cross h⟩
  intro x hx y hy e
  apply (closing_strict h).injOn hx hy
  simp only [Function.comp_apply, e]

private theorem arc_deriv (s : Scales f) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (s.arc p) ((s.backward p.2 - s.forward p.1) • deriv f (s.clock p t)) t :=
  (s.velocity _).scomp t hasDerivAt_lineMap

/-- For a good pair `p` at scales `s`, if `L` is positive on the velocity of `f` at
`s.clock p t`, the arc family rises along `L` at `(p, t)` relative to `s.pairs × [0, 1]`. -/
theorem arc_rise (h : p ∈ s.pairs) {L : R3 →L[ℝ] ℝ} {t : ℝ}
    (hl : 0 < L (deriv f (s.clock p t))) : Rising s.pairs s.arc p (Icc 0 1) t L := by
  have ct : Continuous (Function.uncurry s.clock) := by
    have := s.continuous_forward
    have := s.continuous_backward
    unfold Function.uncurry clock
    simp only [lineMap_apply_ring]
    fun_prop
  refine Rising.of_deriv (d := fun q x =>
    (s.backward q.2 - s.forward q.1) • deriv f (s.clock q x)) (convex_Icc _ _)
    (s.loop.smooth.continuous.comp ct).continuousWithinAt ?_ (fun _ _ _ _ => s.arc_deriv _ _) ?_
  · exact (((s.continuous_backward.comp (continuous_snd.comp continuous_fst)).sub
      (s.continuous_forward.comp (continuous_fst.comp continuous_fst))).smul
        ((s.loop.smooth.continuous_deriv (by norm_num)).comp ct)).continuousWithinAt
  · rw [map_smul, smul_eq_mul]
    exact mul_pos (sub_pos.mpr (s.cuts_lt (show s.Good _ _ from h).lo)) hl

private theorem tip_cont (s : Scales f) {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
      (hne : f (a p) ≠ f (b p)) : ContinuousAt (fun q => s.tip (a q) (b q)) p := by
    have cf := s.loop.smooth.continuous
    have he : dist (f (a p)) (f (b p)) ≠ 0 := (dist_pos.mpr hne).ne'
    unfold tip
    simp only [lineMap_apply_module']
    have h₁ := (cf.comp ha).continuousAt (x := p)
    have h₂ := (cf.comp hb).continuousAt (x := p)
    exact ((continuousAt_const.div (h₁.dist h₂) he).smul (h₂.sub h₁)).add h₁

private theorem closing_rise (h : p ∈ s.pairs) {L : R3 →L[ℝ] ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hl : t ≤ 1 / 3 → L (f (s.forward p.1)) < L (s.tip p.1 p.2))
    (hm : t ∈ Icc (1 / 3 : ℝ) (2 / 3) → L (s.tip p.1 p.2) < L (s.tip p.2 p.1))
    (hr : 2 / 3 ≤ t → L (s.tip p.2 p.1) < L (f (s.backward p.2))) :
    Rising s.pairs s.closing p (Icc 0 1) t L := by
  have hh : s.Good p.1 p.2 := h
  have cf := s.loop.smooth.continuous
  have ca := s.continuous_forward
  have cb := s.continuous_backward
  unfold closing
  exact poly.rising (S := s.pairs) (p := p) (t := t) (L := L)
    (A := fun q => f (s.forward q.1)) (B := fun q => s.tip q.1 q.2)
    (C := fun q => s.tip q.2 q.1) (D := fun q => f (s.backward q.2))
    h ht ((cf.comp (ca.comp continuous_fst)).continuousWithinAt)
    (s.tip_cont continuous_fst continuous_snd hh.ne).continuousWithinAt
    (s.tip_cont continuous_snd continuous_fst hh.ne.symm).continuousWithinAt
    ((cf.comp (cb.comp continuous_snd)).continuousWithinAt) hl hm hr

private theorem middle_rise (h : p ∈ s.pairs) {t} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ L, Rising s.pairs s.closing p (Icc 0 1) t L := by
  have g : s.Good p.1 p.2 := h
  rcases le_or_gt t (1 / 3) with hl | hl
  · refine ⟨innerSL ℝ (s.tip p.1 p.2 - f p.1), closing_rise h (Ioo_subset_Icc_self ht)
      (fun _ => radial_lt ((s.forward_dist _).trans (s.tip_dist g.ne).symm) g.left_ne)
      (fun _ => s.tip_projection g.separated) (fun h' => ?_)⟩
    linarith
  rcases lt_or_ge t (2 / 3) with hr | hr
  · refine ⟨innerSL ℝ (s.tip p.2 p.1 - s.tip p.1 p.2), closing_rise h (Ioo_subset_Icc_self ht)
      (fun h' => (hl.not_ge h').elim) (fun _ => ?_) (fun h' => (hr.not_ge h').elim)⟩
    simp only [innerSL_apply_apply]
    rw [← sub_pos, ← inner_sub_right]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr g.different.symm)
  · refine ⟨-innerSL ℝ (s.tip p.2 p.1 - f p.2), closing_rise h (Ioo_subset_Icc_self ht)
      (fun h' => (hl.not_ge h').elim) (fun _ => ?_) (fun _ => ?_)⟩
    · exact neg_lt_neg (s.tip_projection g.gap_rev)
    · exact neg_lt_neg (radial_lt ((s.backward_dist _).trans (s.tip_dist g.ne.symm).symm)
        g.right_ne.symm)

/-- For any scales `s`, the arcs and closing paths over the good pairs form an `ArcFamily`. They
are paired. For each good pair and each interior time, each family has a rising projection
there. At each endpoint there is a projection along which the arcs rise and the closing paths
rise with the sign reversed. -/
theorem family (s : Scales f) : ArcFamily s.pairs s.arc s.closing := by
  refine ⟨fun _ => paired, fun p h x _ => ?_, fun _ h _ ht => middle_rise h ht, ?_⟩
  · exact ⟨innerSL ℝ (deriv f (s.clock p x)), arc_rise h
      (real_inner_self_pos.mpr (s.loop.regular _))⟩
  intro p h x hx
  have g : s.Good p.1 p.2 := h
  rcases hx with rfl | rfl
  · let L := innerSL ℝ (f (s.forward p.1) - f p.1)
    refine ⟨L, arc_rise h ?_, closing_rise h (by simp) (fun _ => ?_) (by norm_num) (by norm_num)⟩
    · rw [clock_zero]
      simp only [L, innerSL_apply_apply]
      rw [real_inner_comm]
      exact s.chord (s.forward_mem _).1 (by linarith [(s.forward_mem p.1).2, s.pos, s.gap])
        (by linarith [s.window_pos])
    · exact neg_lt_neg (radial_lt ((s.tip_dist g.ne).trans (s.forward_dist _).symm) g.left_ne.symm)
  · let L := -innerSL ℝ (f (s.backward p.2) - f p.2)
    refine ⟨L, arc_rise h ?_, closing_rise h (by simp) (by norm_num) (by norm_num) (fun _ => ?_)⟩
    · rw [clock_one]
      simp only [L, neg_apply, innerSL_apply_apply]
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
      exact s.chord (s.backward_mem _).2 (by linarith [s.window_pos])
        (by linarith [(s.backward_mem p.2).1, s.pos, s.gap])
    · unfold L
      rw [neg_neg]
      exact radial_lt ((s.tip_dist g.ne.symm).trans (s.backward_dist _).symm) g.right_ne

/-- For a good pair `p` at scales `s`, the capped curve is a continuous simple loop of period
one. -/
theorem capped_loop (h : p ∈ s.pairs) : Loop (s.capped p) := (s.family.projects h).loop

/-- For a good pair `p` at scales `s`, each time has a neighborhood on which some continuous
linear projection increases strictly along the capped curve. -/
theorem capped_rise (h : p ∈ s.pairs) : LocalRise (s.capped p) := by
  intro t
  obtain ⟨L, U, hu, hm, _⟩ := (s.family.projects h).rises t
  exact ⟨L, U, hu, hm⟩

end Scales

end MathlibExt.Topology.Knot.CappedArc
