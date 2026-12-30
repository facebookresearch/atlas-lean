/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Exits
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
import MathlibExt.Topology.Knot.CappedArc.Barrier

/-!
# Bad arcs and the two ends of the rectangle

For parameters in the allowed gap range, the retained arc is cut at its two sphere exits.
An intersection of this closed arc with the chord lies at least the fixed cutoff distance from both
endpoints. The triangle equality records chord membership by a closed condition.
-/

@[expose] public section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff

variable {f : ℝ → R3}

/-- Between any two parameters less than one unit apart, at most one
interior parameter maps into the closed chord between their images. -/
def UniqueMiddle (f : ℝ → R3) : Prop :=
  ∀ a b, b < a + 1 → ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
    f x ∈ segment ℝ (f a) (f b) → f y ∈ segment ℝ (f a) (f b) → x = y

namespace Scales

variable (s : Scales f)

/-- An ordered pair of parameters in the allowed gap range is good if the
closed arc between the forward and backward exits misses the chord. -/
structure Good (a b : ℝ) : Prop where
  lo : a + s.δ ≤ b
  hi : b ≤ a + 1 - s.δ
  clear : ∀ x ∈ Icc (s.forward a) (s.backward b), f x ∉ segment ℝ (f a) (f b)

variable {s} {a b : ℝ}

/-- For a good pair `(a, b)` at scales `s`, the first parameter is strictly less than the
second. -/
theorem Good.lt (h : s.Good a b) : a < b := by linarith [s.pos, h.lo]

/-- For a good pair `(a, b)` at scales `s`, `b` is strictly less than one period past `a`. -/
theorem Good.short (h : s.Good a b) : b < a + 1 := by linarith [s.pos, h.hi]

/-- For a good pair `(a, b)` at scales `s`, the distance from `f a` to `f b` is at least
`4 * s.ρ`. -/
theorem Good.separated (h : s.Good a b) : 4 * s.ρ ≤ dist (f a) (f b) :=
  s.sep _ _ (by linarith [h.lo, s.pos]) (by linarith [h.hi, s.pos])

/-- For a good pair `(a, b)` at scales `s` and any `x` from `s.forward a` to `s.backward b`
inclusive, `f x` is at distance at least `s.ρ` from each of `f a` and `f b`. -/
theorem Good.outside (h : s.Good a b) {x} (hx : x ∈ Icc (s.forward a) (s.backward b)) :
    s.ρ ≤ dist (f x) (f a) ∧ s.ρ ≤ dist (f x) (f b) :=
  ⟨s.after_forward hx.1 (by linarith [hx.2, (s.backward_mem b).2, h.hi, s.pos]),
    s.before_backward (by linarith [hx.1, (s.forward_mem a).1, h.hi, s.pos]) hx.2⟩

variable (s)

/-- Pairs of endpoints for which the gap and nonintersection conditions hold. -/
def pairs : Set (ℝ × ℝ) := {p | s.Good p.1 p.2}

private def box : Set (ℝ × ℝ) := Icc (-2, s.δ) (2, 1 - s.δ)

private def bad : Set ((ℝ × ℝ) × ℝ) :=
  {z | z.1 ∈ s.box ∧ z.2 ∈ Icc (s.forward z.1.1) (s.backward (z.1.1 + z.1.2)) ∧
    f z.2 ∈ segment ℝ (f z.1.1) (f (z.1.1 + z.1.2))}

private theorem bounds {p : ℝ × ℝ} {x : ℝ} (h : (p, x) ∈ s.bad) :
    x ∈ Ioo p.1 (p.1 + p.2) ∧ p.1 + p.2 < p.1 + 1 := by
  have hu : p.2 ≤ 1 - s.δ := h.1.2.2
  exact ⟨⟨(s.forward_mem _).1.trans_le h.2.1.1, h.2.1.2.trans_lt (s.backward_mem _).2⟩,
    by linarith [s.pos]⟩

private theorem compact_bad : IsCompact s.bad := by
  have cf := s.loop.smooth.continuous
  have ca := s.continuous_forward
  have cb := s.continuous_backward
  have hK := (show IsCompact (s.box ×ˢ Icc (-2 : ℝ) 3) from isCompact_Icc.prod isCompact_Icc)
  refine hK.of_isClosed_subset ?_ ?_
  · unfold bad box
    simp only [mem_Icc, mem_segment_iff_wbtw, ← dist_add_dist_eq_iff,
      ofPred_and]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (((isClosed_le (by fun_prop) continuous_snd).inter (isClosed_le continuous_snd
        (by fun_prop))).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  · rintro ⟨p, x⟩ h
    obtain ⟨⟨hx, hx'⟩, hu⟩ := s.bounds h
    exact ⟨h.1, (show (-2 : ℝ) ≤ p.1 from h.1.1.1).trans hx.le,
      by change x ≤ 3; linarith [show p.1 ≤ 2 from h.1.2.1]⟩

private theorem good_iff (p) (hp : p ∈ s.box) :
    s.Good p.1 (p.1 + p.2) ↔ ∀ x, (p, x) ∉ s.bad := by
  refine ⟨fun h x hx => h.clear x hx.2.1 hx.2.2, fun h => ⟨?_, ?_, ?_⟩⟩
  · linarith [show s.δ ≤ p.2 from hp.1.2]
  · linarith [show p.2 ≤ 1 - s.δ from hp.2.2]
  · exact fun x hx e => h x ⟨hp, hx, e⟩

/-- Suppose the norm on the smooth loop attains its maximum at zero and
each chord across a parameter gap shorter than one period meets the open
arc at most once. If a predicate is locally constant on the good pairs and holds
for all good gaps of length `δ`, then it holds for some good gap of length
`1 - δ`. -/
theorem reach_long (extreme : ∀ x, ‖f x‖ ≤ ‖f 0‖) (hu : UniqueMiddle f)
    (P : ℝ × ℝ → Prop)
    (loc : ∀ p ∈ s.pairs, ∀ᶠ q in 𝓝[s.pairs] p, P q ↔ P p)
    (bot : ∀ a b, s.Good a b → b = a + s.δ → P (a, b)) :
    ∃ a b, s.Good a b ∧ b = a + (1 - s.δ) ∧ P (a, b) := by
  let T := fun p : ℝ × ℝ => (p.1, p.1 + p.2)
  have sign (p x y) (hx : (p, x) ∈ s.bad) (hy : (p, y) ∈ s.bad)
      (hx' : x ≤ 0) (hy' : 0 ≤ y) : False := by
    obtain ⟨h, k⟩ := s.bounds hx
    have e := hu _ _ k _ h _ (s.bounds hy).1 hx.2.2 hy.2.2
    have h₀ : x = 0 := by linarith
    subst h₀
    have hm : Sbtw ℝ (f p.1) (f 0) (f (p.1 + p.2)) :=
      ⟨mem_segment_iff_wbtw.mp hx.2.2,
        (s.loop.simple _ _ h.1 (h.2.trans k)).symm,
        s.loop.simple _ _ h.2 (by linarith [h.1])⟩
    have he := hm.dist_lt_max_dist 0
    simp only [dist_zero_right] at he
    exact he.not_ge (max_le (extreme _) (extreme _))
  have left (p x) (hx : (p, x) ∈ s.bad) (e : p.1 = -2) : x < 0 := by
    linarith [(s.bounds hx).1.2, (s.bounds hx).2]
  have right (p x) (hx : (p, x) ∈ s.bad) (e : p.1 = 2) : 0 < x := by
    linarith [(s.bounds hx).1.1]
  have near (p) (hp : p ∈ s.box) (h : ∀ x, (p, x) ∉ s.bad) :
      ∀ᶠ q in 𝓝[s.box] p, P (T q) ↔ P (T p) := by
    have ht : T p ∈ s.pairs := (s.good_iff p hp).mpr h
    have ct : Continuous T := by unfold T; fun_prop
    have avoid : p ∉ Prod.fst '' s.bad := by
      rintro ⟨⟨u, x⟩, hx, rfl⟩
      exact h x hx
    have ev := (s.compact_bad.image continuous_fst).isClosed.isOpen_compl.eventually_mem avoid
    filter_upwards [eventually_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds,
      (ct.continuousWithinAt (x := p) (s := s.box)).eventually
        (eventually_nhdsWithin_iff.mp (loc _ ht))] with q hq hq' hd
    exact hd ((s.good_iff q hq).mpr fun x hx => hq' ⟨(q, x), hx, rfl⟩)
  obtain ⟨p, hp, h, he, hP⟩ := rectangle_barrier (by norm_num : (-2 : ℝ) < 2)
    (show s.δ < 1 - s.δ by linarith [s.gap_lt]) s.compact_bad sign left right (P ∘ T) near
    (fun q hq h e => bot _ _ ((s.good_iff q hq).mpr h) (by rw [e]))
  exact ⟨p.1, p.1 + p.2, (s.good_iff p hp).mpr h, by rw [he], hP⟩

end Scales

end MathlibExt.Topology.Knot.CappedArc
