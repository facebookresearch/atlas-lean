/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SzemerediTrotter.CrossingLemma
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Geometry.SzemerediTrotter.PlanarSweep

/-!
# A planar edge bound for drawings by `x`-monotone arcs

A drawing of a graph whose vertices have distinct abscissae and whose edges are graphs of
continuous functions over the interval between the abscissae of their endpoints has, in each
crossing-free subdrawing, at most three times as many edges as vertices.

The proof is a left-to-right sweep. It is adapted from the straight-line sweep in
`MathlibExt/Geometry/SzemerediTrotter/PlanarSweep.lean`: the linear height of a segment is replaced
by the height function of the arc, and the slope order of the edges leaving a vertex is replaced by
the order of their heights at a fixed abscissa just to the right of that vertex
(`MonotoneSweep.MonotoneDrawing.key`). By the intermediate value theorem, two distinct arcs of a
crossing-free subdrawing keep a strict vertical order on any open interval of common abscissae.

## Main results

* `UnitCircleIncidence.MonotoneSweep.MonotoneDrawing.card_edges_le_three_mul`: a drawing by
  `x`-monotone arcs that meet only at vertices has at most three times as many edges as vertices.
* `UnitCircleIncidence.monotone_edge_bound`: the same bound for crossing-free subdrawings of a
  `GraphDrawing` whose edges are graphs of continuous functions.
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidence

open Set Function MathlibExt.Geometry.SzemerediTrotter
open scoped Topology

noncomputable section

namespace MonotoneSweep

/-- An `x`-monotone arc from `start` to `finish`, where `start.1 < finish.1`: the graph of the
continuous function `height` over `[start.1, finish.1]`, with `height start.1 = start.2` and
`height finish.1 = finish.2`. Only the values of `height` on that interval describe the arc. -/
structure MonotoneArc where
  /-- The left endpoint. -/
  start : ℝ × ℝ
  /-- The right endpoint. -/
  finish : ℝ × ℝ
  forward : start.1 < finish.1
  /-- The function whose graph over `[start.1, finish.1]` is the arc. -/
  height : ℝ → ℝ
  continuous_height : Continuous height
  height_start : height start.1 = start.2
  height_finish : height finish.1 = finish.2

namespace MonotoneArc

/-- The points of the arc `e`: the graph of `e.height` over `[e.start.1, e.finish.1]`. -/
def curve (e : MonotoneArc) : Set (ℝ × ℝ) :=
  (fun x => (x, e.height x)) '' Icc e.start.1 e.finish.1

/-- For an abscissa `x` in `[e.start.1, e.finish.1]`, the point `(x, e.height x)` lies on `e`. -/
theorem mk_mem_curve (e : MonotoneArc) {x : ℝ} (hx : x ∈ Icc e.start.1 e.finish.1) :
    (x, e.height x) ∈ e.curve :=
  ⟨x, hx, rfl⟩

end MonotoneArc

/-- If the heights of `e` and `f` differ at every point of a preconnected set `s`, and `e` is below
`f` at one point of `s`, then `e` is below `f` at every point of `s`. -/
theorem height_lt_of_ne_on {e f : MonotoneArc} {s : Set ℝ} (hs : IsPreconnected s)
    (hsep : ∀ z ∈ s, e.height z ≠ f.height z) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hlt : e.height x < f.height x) : e.height y < f.height y := by
  by_contra! hle
  obtain ⟨z, hz, heq⟩ := hs.intermediate_value₂ hx hy e.continuous_height.continuousOn
    f.continuous_height.continuousOn hlt.le hle
  exact hsep z hz heq

/-- If `l < x`, the arcs `e` and `f` have different heights at every abscissa of `(l, x]`, and `e`
is below `f` at `x`, then `e` is at or below `f` at `l`. -/
theorem height_le_at_left {e f : MonotoneArc} {l x : ℝ} (hlx : l < x)
    (hsep : ∀ z ∈ Ioc l x, e.height z ≠ f.height z)
    (horder : e.height x < f.height x) :
    e.height l ≤ f.height l := by
  by_contra! h
  let diff z := e.height z - f.height z
  have hc : Continuous diff := e.continuous_height.sub f.continuous_height
  have hl : 0 < diff l := sub_pos.mpr h
  have hr : diff x < 0 := sub_neg.mpr horder
  obtain ⟨z, hz, he⟩ :=
    intermediate_value_Icc' hlx.le hc.continuousOn ⟨hr.le, hl.le⟩
  have hzl : l < z := hz.1.lt_of_ne (by
    intro heq
    subst z
    exact hl.ne' he)
  exact hsep z ⟨hzl, hz.2⟩ (sub_eq_zero.mp he)

/-- If `l < x`, the arcs `e` and `f` have different heights at every abscissa of `[l, x)`, and `e`
is below `f` at `l`, then `e` is at or below `f` at `x`. -/
theorem height_le_at_right {e f : MonotoneArc} {l x : ℝ} (hlx : l < x)
    (hsep : ∀ z ∈ Ico l x, e.height z ≠ f.height z)
    (horder : e.height l < f.height l) :
    e.height x ≤ f.height x := by
  by_contra! h
  let diff z := e.height z - f.height z
  have hc : Continuous diff := e.continuous_height.sub f.continuous_height
  have hl : diff l < 0 := sub_neg.mpr horder
  have hr : 0 < diff x := sub_pos.mpr h
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hlx.le hc.continuousOn ⟨hl.le, hr.le⟩
  have hzx : z < x := hz.2.lt_of_ne (by
    intro heq
    subst z
    exact hr.ne' he)
  exact hsep z ⟨hz.1, hzx⟩ (sub_eq_zero.mp he)

/-- Let `e` and `f` leave the same vertex and let `g` be strictly between them at an abscissa `x` at
which all three arcs are active. Suppose `g` stays disjoint from `e` and from `f` over their common
open spans (`hne_left`, `hne_right`), the start of `e` lies on `g` only if it is the start of `g`
(`hstart`), and when `g` starts to the right of the common start its start lies on neither `e` nor
`f` (`hboundary_left`, `hboundary_right`). Then either `g` leaves the same vertex, or it starts
strictly to the right of that vertex and strictly between `e` and `f` at its own starting
abscissa. -/
theorem intervening_edge_start {e f g : MonotoneArc} {x : ℝ}
    (hs : e.start = f.start)
    (he : x ∈ Ioo e.start.1 e.finish.1) (hf : x ∈ Ioo f.start.1 f.finish.1)
    (hg : x ∈ Ioo g.start.1 g.finish.1)
    (hleft : e.height x < g.height x)
    (hright : g.height x < f.height x)
    (hne_left : ∀ z ∈ Ioo (max e.start.1 g.start.1) (min e.finish.1 g.finish.1),
      e.height z ≠ g.height z)
    (hne_right : ∀ z ∈ Ioo (max f.start.1 g.start.1) (min f.finish.1 g.finish.1),
      g.height z ≠ f.height z)
    (hstart : e.start ∈ g.curve → e.start = g.start)
    (hboundary_left : e.start.1 < g.start.1 → g.start ∉ e.curve)
    (hboundary_right : f.start.1 < g.start.1 → g.start ∉ f.curve) :
    g.start = e.start ∨
      (e.start.1 < g.start.1 ∧ e.height g.start.1 < g.start.2 ∧
        g.start.2 < f.height g.start.1) := by
  let l := max e.start.1 g.start.1
  have hlx : l < x := max_lt he.1 hg.1
  have hle : e.height l ≤ g.height l := height_le_at_left hlx
    (fun z hz => hne_left z ⟨hz.1, lt_min (hz.2.trans_lt he.2) (hz.2.trans_lt hg.2)⟩)
    hleft
  have hge : g.height l ≤ f.height l := height_le_at_left hlx
    (fun z hz => hne_right z
      ⟨by simpa only [← hs] using hz.1, lt_min (hz.2.trans_lt hf.2) (hz.2.trans_lt hg.2)⟩)
    hright
  by_cases h : e.start.1 < g.start.1
  · have hl : l = g.start.1 := max_eq_right h.le
    rw [hl, g.height_start] at hle hge
    refine Or.inr ⟨h, hle.lt_of_ne ?_, hge.lt_of_ne ?_⟩
    · intro heq
      apply hboundary_left h
      have hm := e.mk_mem_curve ⟨h.le, hg.1.le.trans he.2.le⟩
      rwa [heq] at hm
    · intro heq
      have h' : f.start.1 < g.start.1 := by rwa [← hs]
      apply hboundary_right h'
      have hm := f.mk_mem_curve ⟨h'.le, hg.1.le.trans hf.2.le⟩
      rwa [← heq] at hm
  · have h' := le_of_not_gt h
    have hl : l = e.start.1 := max_eq_left h'
    rw [hl] at hle hge
    rw [e.height_start] at hle
    have hge' : g.height e.start.1 ≤ e.start.2 := by
      simpa only [hs, f.height_start] using hge
    have heq : g.height e.start.1 = e.start.2 := hge'.antisymm hle
    left
    symm
    apply hstart
    have hm := g.mk_mem_curve ⟨h', he.1.le.trans hg.2.le⟩
    rwa [heq] at hm

/-- A gap's two boundaries, together with its terminal point. The terminal point lies to the right
of the starts of both boundaries and at or before both of their finishes; the boundaries are
strictly separated at its abscissa and the point lies between them (inclusively). -/
structure ChargedGap where
  /-- The lower boundary of the gap. -/
  lower : MonotoneArc
  /-- The upper boundary of the gap. -/
  upper : MonotoneArc
  /-- The vertex the gap is charged to. -/
  terminal : ℝ × ℝ
  lowerStarted : lower.start.1 < terminal.1
  upperStarted : upper.start.1 < terminal.1
  lowerActive : terminal.1 ≤ lower.finish.1
  upperActive : terminal.1 ≤ upper.finish.1
  sepAtTerminal : lower.height terminal.1 < upper.height terminal.1
  lowerBound : lower.height terminal.1 ≤ terminal.2
  upperBound : terminal.2 ≤ upper.height terminal.1

/-- The terminal point of the gap lies strictly below its upper boundary. -/
def ChargedGap.upperSlot (gap : ChargedGap) : Prop :=
  gap.terminal.2 < gap.upper.height gap.terminal.1

/-- If two gaps have the same terminal point and are charged to the same side, there is a common
abscissa `x` before that terminal point, after the starts of all four boundaries, at which the two
gaps overlap: each gap is nonempty there, and each lower boundary is below the other gap's upper
boundary. -/
theorem ChargedGap.exists_overlap {a b : ChargedGap} (hpoint : a.terminal = b.terminal)
    (hslot : a.upperSlot ↔ b.upperSlot) :
    ∃ x < a.terminal.1,
      max a.lower.start.1 a.upper.start.1 < x ∧ max b.lower.start.1 b.upper.start.1 < x ∧
      a.lower.height x < a.upper.height x ∧ b.lower.height x < b.upper.height x ∧
      a.lower.height x < b.upper.height x ∧ b.lower.height x < a.upper.height x := by
  have ha := a.sepAtTerminal
  have hb : b.lower.height a.terminal.1 < b.upper.height a.terminal.1 := by
    rw [hpoint]
    exact b.sepAtTerminal
  have hcross : a.lower.height a.terminal.1 < b.upper.height a.terminal.1 ∧
      b.lower.height a.terminal.1 < a.upper.height a.terminal.1 := by
    by_cases h : a.upperSlot
    · have h' := hslot.mp h
      unfold ChargedGap.upperSlot at h h'
      rw [← hpoint] at h'
      have hbl := b.lowerBound
      rw [← hpoint] at hbl
      exact ⟨a.lowerBound.trans_lt h', hbl.trans_lt h⟩
    · have h' := mt hslot.mpr h
      unfold ChargedGap.upperSlot at h h'
      have ha' := a.upperBound.antisymm (le_of_not_gt h)
      have hb' := b.upperBound.antisymm (le_of_not_gt h')
      rw [← hpoint] at hb'
      exact ⟨ha.trans_le (ha'.symm.trans hb').le, hb.trans_le (hb'.symm.trans ha').le⟩
  have near (e f : MonotoneArc) (he : e.height a.terminal.1 < f.height a.terminal.1) :
      ∀ᶠ x in 𝓝 a.terminal.1, e.height x < f.height x :=
    e.continuous_height.continuousAt.eventually_lt f.continuous_height.continuousAt he
  have hall := (near a.lower a.upper ha).and
    ((near b.lower b.upper hb).and
      ((near a.lower b.upper hcross.1).and (near b.lower a.upper hcross.2)))
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := hall.exists_Ioo_subset
  have hstarts : max (max a.lower.start.1 a.upper.start.1)
      (max b.lower.start.1 b.upper.start.1) < a.terminal.1 := by
    apply max_lt (max_lt a.lowerStarted a.upperStarted)
    rw [hpoint]
    exact max_lt b.lowerStarted b.upperStarted
  obtain ⟨x, hx, hxa⟩ := exists_between (max_lt hl hstarts)
  have hnear := hsub ⟨(le_max_left _ _).trans_lt hx, hxa.trans hr⟩
  exact ⟨x, hxa, (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hx),
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hx), hnear⟩

/-- A finite drawing by `x`-monotone arcs. An arc contains no vertex other than its own two
endpoints (`vertexOnEdge`), two distinct arcs meet only at vertices (`vertexAtIntersection`), and
distinct arcs do not join the same two vertices (`eq_of_endpoints`). -/
structure MonotoneDrawing where
  /-- The vertices. -/
  vertices : Finset (ℝ × ℝ)
  /-- The edges, each drawn as an `x`-monotone arc. -/
  edges : Finset MonotoneArc
  endpoints : ∀ e ∈ edges, e.start ∈ vertices ∧ e.finish ∈ vertices
  vertexOnEdge : ∀ e ∈ edges, ∀ v ∈ vertices, v ∈ e.curve → v = e.start ∨ v = e.finish
  vertexAtIntersection : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f →
    ∀ q ∈ e.curve, q ∈ f.curve → q ∈ vertices
  eq_of_endpoints : ∀ e ∈ edges, ∀ f ∈ edges, e.start = f.start → e.finish = f.finish → e = f

namespace MonotoneDrawing

variable (D : MonotoneDrawing)

/-- The edges of `D` whose open abscissa interval contains `x`. -/
def activeEdges (x : ℝ) : Set MonotoneArc :=
  {e | e ∈ D.edges ∧ x ∈ Ioo e.start.1 e.finish.1}

/-- Distinct edges active at `x` have distinct heights at `x`. -/
theorem height_injective (x : ℝ) :
    Set.InjOn (fun e => MonotoneArc.height e x) (D.activeEdges x) := by
  intro e he f hf hheight
  by_contra hne
  have he' := e.mk_mem_curve ⟨he.2.1.le, he.2.2.le⟩
  have hf' := f.mk_mem_curve ⟨hf.2.1.le, hf.2.2.le⟩
  have hh : e.height x = f.height x := hheight
  rw [← hh] at hf'
  have hv := D.vertexAtIntersection e he.1 f hf.1 hne _ he' hf'
  rcases D.vertexOnEdge e he.1 _ hv he' with heq | heq
  · exact he.2.1.ne (congrArg Prod.fst heq).symm
  · exact he.2.2.ne (congrArg Prod.fst heq)

/-- Two distinct edges of `D` have different heights at every abscissa strictly inside both of
their abscissa intervals. -/
theorem height_ne {a b : MonotoneArc} (ha : a ∈ D.edges) (hb : b ∈ D.edges) (hne : a ≠ b) :
    ∀ z ∈ Ioo (max a.start.1 b.start.1) (min a.finish.1 b.finish.1),
      a.height z ≠ b.height z := by
  intro z hz heq
  exact hne (D.height_injective z
    ⟨ha, (le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
    ⟨hb, (le_max_right _ _).trans_lt hz.1, hz.2.trans_le (min_le_right _ _)⟩ heq)

/-- Some `δ > 0` is shorter than the abscissa interval of every edge. -/
theorem exists_probe : ∃ δ > 0, ∀ e ∈ D.edges, e.start.1 + δ < e.finish.1 := by
  rcases D.edges.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨e, -, hmin⟩ := D.edges.exists_min_image (fun e => e.finish.1 - e.start.1) h
    have he := e.forward
    refine ⟨(e.finish.1 - e.start.1) / 2, by linarith, fun f hf => ?_⟩
    have h1 : e.finish.1 - e.start.1 ≤ f.finish.1 - f.start.1 := hmin f hf
    linarith

/-- A positive offset shorter than the abscissa interval of every edge of `D`. -/
def probe : ℝ :=
  D.exists_probe.choose

/-- The probe offset is positive. -/
theorem probe_pos : 0 < D.probe :=
  D.exists_probe.choose_spec.1

/-- Every edge of `D` is longer than the probe offset. -/
theorem lt_finish_of_probe {e : MonotoneArc} (he : e ∈ D.edges) :
    e.start.1 + D.probe < e.finish.1 :=
  D.exists_probe.choose_spec.2 e he

/-- The height of `e` at the abscissa `D.probe` to the right of its start; it orders the edges
of `D` leaving one vertex from bottom to top. -/
def key (e : MonotoneArc) : ℝ :=
  e.height (e.start.1 + D.probe)

/-- For edges `a` and `b` of `D` leaving the same vertex and an abscissa `x` strictly inside both
of their abscissa intervals, `a` is below `b` at `x` exactly when `D.key a < D.key b`. -/
theorem height_lt_iff_key_lt {a b : MonotoneArc} (ha : a ∈ D.edges) (hb : b ∈ D.edges)
    (hs : a.start = b.start) {x : ℝ} (hxa : x ∈ Ioo a.start.1 a.finish.1)
    (hxb : x < b.finish.1) :
    a.height x < b.height x ↔ D.key a < D.key b := by
  by_cases hab : a = b
  · subst hab
    simp
  have hsep := D.height_ne ha hb hab
  rw [← hs, max_self] at hsep
  have hxs : x ∈ Ioo a.start.1 (min a.finish.1 b.finish.1) := ⟨hxa.1, lt_min hxa.2 hxb⟩
  have hps : a.start.1 + D.probe ∈ Ioo a.start.1 (min a.finish.1 b.finish.1) :=
    ⟨lt_add_of_pos_right _ D.probe_pos,
      lt_min (D.lt_finish_of_probe ha) (by rw [hs]; exact D.lt_finish_of_probe hb)⟩
  change _ ↔ a.height (a.start.1 + D.probe) < b.height (b.start.1 + D.probe)
  rw [← hs]
  exact ⟨height_lt_of_ne_on isPreconnected_Ioo hsep hxs hps,
    height_lt_of_ne_on isPreconnected_Ioo hsep hps hxs⟩

/-- The boundaries of a gap leave the same vertex and are consecutive in the `key` order. -/
structure OutgoingGap where
  /-- The lower boundary. -/
  lower : MonotoneArc
  /-- The upper boundary. -/
  upper : MonotoneArc
  lowerMem : lower ∈ D.edges
  upperMem : upper ∈ D.edges
  sameStart : lower.start = upper.start
  keyLt : D.key lower < D.key upper
  noBetween : ∀ e ∈ D.edges, e.start = lower.start →
    ¬ (D.key lower < D.key e ∧ D.key e < D.key upper)

namespace OutgoingGap

variable {D}

/-- The lower boundary of a gap is strictly below its upper boundary at every abscissa to the right
of their common start, up to and including the earlier of their finishes. -/
theorem height_lt (gap : D.OutgoingGap) {x : ℝ} (hx : gap.lower.start.1 < x)
    (hxf : x ≤ min gap.lower.finish.1 gap.upper.finish.1) :
    gap.lower.height x < gap.upper.height x := by
  have hne : gap.lower ≠ gap.upper := fun h => gap.keyLt.ne (congrArg D.key h)
  have hus : gap.upper.start.1 = gap.lower.start.1 := by rw [gap.sameStart]
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  have hyf := hyx.trans_le hxf
  have hlty : gap.lower.height y < gap.upper.height y :=
    (D.height_lt_iff_key_lt gap.lowerMem gap.upperMem gap.sameStart
      ⟨hy, hyf.trans_le (min_le_left _ _)⟩ (hyf.trans_le (min_le_right _ _))).mpr gap.keyLt
  have hsep := D.height_ne gap.lowerMem gap.upperMem hne
  have hle : gap.lower.height x ≤ gap.upper.height x := height_le_at_right hyx
    (fun z hz => hsep z ⟨by rw [hus, max_self]; exact hy.trans_le hz.1, hz.2.trans_le hxf⟩)
    hlty
  refine hle.lt_of_ne fun heq => hne ?_
  have hpl := gap.lower.mk_mem_curve ⟨hx.le, hxf.trans (min_le_left _ _)⟩
  have hpu := gap.upper.mk_mem_curve ⟨by rw [hus]; exact hx.le, hxf.trans (min_le_right _ _)⟩
  rw [← heq] at hpu
  have hv := D.vertexAtIntersection _ gap.lowerMem _ gap.upperMem hne _ hpl hpu
  have finish_of {e : MonotoneArc} (he : e ∈ D.edges) (hxs : e.start.1 < x)
      (hp : (x, gap.lower.height x) ∈ e.curve) : (x, gap.lower.height x) = e.finish := by
    rcases D.vertexOnEdge e he _ hv hp with h | h
    · exact absurd (congrArg Prod.fst h : x = e.start.1) hxs.ne'
    · exact h
  exact D.eq_of_endpoints _ gap.lowerMem _ gap.upperMem gap.sameStart
    ((finish_of gap.lowerMem hx hpl).symm.trans
      (finish_of gap.upperMem (by rw [hus]; exact hx) hpu))

/-- A vertex `v` is a terminal candidate of a gap if it lies strictly to the right of the common
start, at or before the earlier finish, and between the two boundaries (inclusively). -/
def TerminalCandidate (gap : D.OutgoingGap) (v : ℝ × ℝ) : Prop :=
  gap.lower.start.1 < v.1 ∧ v.1 ≤ min gap.lower.finish.1 gap.upper.finish.1 ∧
  gap.lower.height v.1 ≤ v.2 ∧ v.2 ≤ gap.upper.height v.1

/-- Every gap has a terminal candidate: the finish of whichever boundary finishes first. -/
theorem exists_candidate (gap : D.OutgoingGap) :
    ∃ v ∈ D.vertices, gap.TerminalCandidate v := by
  rcases le_total gap.lower.finish.1 gap.upper.finish.1 with h | h
  · have hlt := gap.height_lt gap.lower.forward (le_min le_rfl h)
    rw [gap.lower.height_finish] at hlt
    exact ⟨gap.lower.finish, (D.endpoints _ gap.lowerMem).2, gap.lower.forward,
      le_min le_rfl h, gap.lower.height_finish.le, hlt.le⟩
  · have hforward : gap.lower.start.1 < gap.upper.finish.1 := by
      rw [gap.sameStart]
      exact gap.upper.forward
    have hlt := gap.height_lt hforward (le_min h le_rfl)
    rw [gap.upper.height_finish] at hlt
    exact ⟨gap.upper.finish, (D.endpoints _ gap.upperMem).2, hforward,
      le_min h le_rfl, hlt.le, gap.upper.height_finish.symm.le⟩

/-- A gap has a terminal candidate of least abscissa. -/
theorem exists_first_terminal (gap : D.OutgoingGap) :
    ∃ v ∈ D.vertices, gap.TerminalCandidate v ∧
      ∀ w ∈ D.vertices, gap.TerminalCandidate w → v.1 ≤ w.1 := by
  classical
  let candidates := D.vertices.filter gap.TerminalCandidate
  have hnonempty : candidates.Nonempty := by
    obtain ⟨v, hv, hc⟩ := gap.exists_candidate
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hc⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image candidates Prod.fst hnonempty
  have hv' := Finset.mem_filter.mp hv
  exact ⟨v, hv'.1, hv'.2, fun w hw hc => hmin w (Finset.mem_filter.mpr ⟨hw, hc⟩)⟩

/-- A terminal candidate of least abscissa of the gap. -/
def firstTerminal (gap : D.OutgoingGap) : ℝ × ℝ :=
  gap.exists_first_terminal.choose

/-- The first terminal candidate is a vertex, a terminal candidate, and of least abscissa among
the terminal candidates. -/
theorem firstTerminal_spec (gap : D.OutgoingGap) :
    gap.firstTerminal ∈ D.vertices ∧ gap.TerminalCandidate gap.firstTerminal ∧
      ∀ w ∈ D.vertices, gap.TerminalCandidate w → gap.firstTerminal.1 ≤ w.1 :=
  gap.exists_first_terminal.choose_spec

/-- The gap charged to its first terminal candidate. -/
def charge (gap : D.OutgoingGap) : ChargedGap :=
  let hc := gap.firstTerminal_spec.2.1
  { lower := gap.lower
    upper := gap.upper
    terminal := gap.firstTerminal
    lowerStarted := hc.1
    upperStarted := by rw [← gap.sameStart]; exact hc.1
    lowerActive := (le_min_iff.mp hc.2.1).1
    upperActive := (le_min_iff.mp hc.2.1).2
    sepAtTerminal := gap.height_lt hc.1 hc.2.1
    lowerBound := hc.2.2.1
    upperBound := hc.2.2.2 }

/-- Strictly between the common start of a gap and its first terminal candidate, no edge of `D`
passes strictly between the two boundaries. -/
theorem empty_before_charge (gap : D.OutgoingGap) {x : ℝ}
    (hstart : gap.lower.start.1 < x) (hterm : x < gap.firstTerminal.1)
    {e : MonotoneArc} (he : e ∈ D.activeEdges x) :
    ¬ (gap.lower.height x < e.height x ∧ e.height x < gap.upper.height x) := by
  rintro ⟨hl, hr⟩
  have hc := gap.firstTerminal_spec
  have hlx : gap.lower ∈ D.activeEdges x :=
    ⟨gap.lowerMem, hstart, hterm.trans_le gap.charge.lowerActive⟩
  have hrStart : gap.upper.start.1 < x := by rwa [← gap.sameStart]
  have hrx : gap.upper ∈ D.activeEdges x :=
    ⟨gap.upperMem, hrStart, hterm.trans_le gap.charge.upperActive⟩
  have heStart := (D.endpoints e he.1).1
  have hleftStart : gap.lower.start ∈ e.curve → gap.lower.start = e.start := by
    intro hm
    rcases D.vertexOnEdge e he.1 _ (D.endpoints _ gap.lowerMem).1 hm with heq | heq
    · exact heq
    · exact ((hstart.trans he.2.2).ne (congrArg Prod.fst heq)).elim
  have boundary {a : MonotoneArc} (ha : a ∈ D.activeEdges x) (hlt : a.start.1 < e.start.1) :
      e.start ∉ a.curve := by
    intro hm
    rcases D.vertexOnEdge a ha.1 _ heStart hm with h | h
    · exact hlt.ne (congrArg Prod.fst h).symm
    · exact (he.2.1.trans ha.2.2).ne (congrArg Prod.fst h)
  rcases intervening_edge_start gap.sameStart hlx.2 hrx.2 he.2 hl hr
      (D.height_ne gap.lowerMem he.1
        (fun h => hl.ne (congrArg (fun a => MonotoneArc.height a x) h)))
      (fun z hz => D.height_ne he.1 gap.upperMem
        (fun h => hr.ne (congrArg (fun a => MonotoneArc.height a x) h)) z (by
          simpa only [max_comm, min_comm] using hz))
      hleftStart (boundary hlx) (boundary hrx) with hsame | hlater
  · have hes : e.start = gap.lower.start := hsame
    exact gap.noBetween e he.1 hes
      ⟨(D.height_lt_iff_key_lt gap.lowerMem he.1 hes.symm hlx.2 he.2.2).mp hl,
        (D.height_lt_iff_key_lt he.1 gap.upperMem (hes.trans gap.sameStart) he.2
          hrx.2.2).mp hr⟩
  · have hlt : e.start.1 < gap.firstTerminal.1 := he.2.1.trans hterm
    have hcand : gap.TerminalCandidate e.start :=
      ⟨hlater.1, hlt.le.trans hc.2.1.2.1, hlater.2.1.le, hlater.2.2.le⟩
    exact hlt.not_ge (hc.2.2 _ heStart hcand)

/-- Two gaps with the same first terminal candidate, charged to the same side of it, are equal. -/
theorem eq_of_same_charge {a b : D.OutgoingGap} (hpoint : a.firstTerminal = b.firstTerminal)
    (hslot : a.charge.upperSlot ↔ b.charge.upperSlot) : a = b := by
  obtain ⟨x, hxt, ha, hb, _, _, hl, hr⟩ := ChargedGap.exists_overlap
    (a := a.charge) (b := b.charge) hpoint hslot
  change x < a.firstTerminal.1 at hxt
  have hxt' : x < b.firstTerminal.1 := by rwa [← hpoint]
  have avail (g : D.OutgoingGap) (hg : max g.lower.start.1 g.upper.start.1 < x)
      (ht : x < g.firstTerminal.1) :
      g.lower ∈ D.activeEdges x ∧ g.upper ∈ D.activeEdges x :=
    ⟨⟨g.lowerMem, (le_max_left _ _).trans_lt hg, ht.trans_le g.charge.lowerActive⟩,
      ⟨g.upperMem, (le_max_right _ _).trans_lt hg, ht.trans_le g.charge.upperActive⟩⟩
  obtain ⟨ha₁, ha₂⟩ := avail a ha hxt
  obtain ⟨hb₁, hb₂⟩ := avail b hb hxt'
  have heq := PlanarSweep.eq_of_overlapping_gaps (D.height_injective x) ha₁ ha₂ hb₁ hb₂
    (fun _ he => a.empty_before_charge ha₁.2.1 hxt he)
    (fun _ he => b.empty_before_charge hb₁.2.1 hxt' he) hl hr
  cases a
  cases b
  cases heq
  rfl

end OutgoingGap

/-- Two edges of `D` with the same start and the same `key` are equal. -/
theorem eq_of_start_and_key {e f : MonotoneArc} (he : e ∈ D.edges) (hf : f ∈ D.edges)
    (hstart : e.start = f.start) (hkey : D.key e = D.key f) : e = f := by
  have hq := D.lt_finish_of_probe hf
  apply D.height_injective (e.start.1 + D.probe)
  · exact ⟨he, lt_add_of_pos_right _ D.probe_pos, D.lt_finish_of_probe he⟩
  · refine ⟨hf, ?_, ?_⟩
    · rw [hstart]
      exact lt_add_of_pos_right _ D.probe_pos
    · rw [hstart]
      exact hq
  · change e.height (e.start.1 + D.probe) = f.height (e.start.1 + D.probe)
    simp only [key] at hkey
    rw [hstart] at hkey ⊢
    exact hkey

private def IsFirst (e : MonotoneArc) : Prop :=
  ∀ f ∈ D.edges, f.start = e.start → D.key e ≤ D.key f

private theorem first_or_gap (e : MonotoneArc) (he : e ∈ D.edges) :
    D.IsFirst e ∨ ∃ gap : D.OutgoingGap, gap.upper = e := by
  classical
  by_cases hfirst : D.IsFirst e
  · exact Or.inl hfirst
  · let smaller := D.edges.filter (fun f => f.start = e.start ∧ D.key f < D.key e)
    have hnonempty : smaller.Nonempty := by
      unfold IsFirst at hfirst
      push Not at hfirst
      obtain ⟨f, hf, hstart, hkey⟩ := hfirst
      exact ⟨f, Finset.mem_filter.mpr ⟨hf, hstart, hkey⟩⟩
    obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image smaller D.key hnonempty
    obtain ⟨hf', hstart, hkey⟩ := Finset.mem_filter.mp hf
    refine Or.inr ⟨⟨f, e, hf', he, hstart, hkey, ?_⟩, rfl⟩
    rintro g hg hstart' ⟨hfg, hge⟩
    exact hfg.not_ge (hmax g (Finset.mem_filter.mpr ⟨hg, hstart'.trans hstart, hge⟩))

/-- A drawing by `x`-monotone arcs that meet only at vertices has at most three times as many edges
as vertices. Each edge is labelled by the vertex it starts at, if it is the lowest edge leaving that
vertex, and otherwise by the first terminal candidate and one of the two sides of the gap that it
bounds from above; distinct edges get distinct labels. -/
theorem card_edges_le_three_mul : D.edges.card ≤ 3 * D.vertices.card := by
  classical
  let V := ↥D.vertices
  let gapLabel (gap : D.OutgoingGap) : V × Bool :=
    (⟨gap.firstTerminal, gap.firstTerminal_spec.1⟩, decide gap.charge.upperSlot)
  let admissible (e : ↥D.edges) (label : V ⊕ (V × Bool)) :=
    match label with
    | .inl v => e.val.start = v.val ∧ D.IsFirst e.val
    | .inr p => ∃ gap : D.OutgoingGap, gap.upper = e.val ∧ gapLabel gap = p
  have hlabel (e : ↥D.edges) : ∃ label, admissible e label := by
    rcases D.first_or_gap e e.property with hfirst | ⟨gap, he⟩
    · exact ⟨.inl ⟨e.val.start, (D.endpoints e e.property).1⟩, rfl, hfirst⟩
    · exact ⟨.inr (gapLabel gap), gap, he, rfl⟩
  choose label hlabel using hlabel
  have hinj : Function.Injective label := by
    intro e f hef
    have he := hlabel e
    have hf := hlabel f
    rw [← hef] at hf
    cases h : label e with
    | inl v =>
      rw [h] at he hf
      obtain ⟨he₁, he₂⟩ := he
      obtain ⟨hf₁, hf₂⟩ := hf
      have hstart := he₁.trans hf₁.symm
      exact Subtype.ext (D.eq_of_start_and_key e.property f.property hstart
        (le_antisymm (he₂ f f.property hstart.symm) (hf₂ e e.property hstart)))
    | inr p =>
      rw [h] at he hf
      obtain ⟨a, ha, haLabel⟩ := he
      obtain ⟨b, hb, hbLabel⟩ := hf
      have heq := haLabel.trans hbLabel.symm
      have hp : a.firstTerminal = b.firstTerminal :=
        congrArg (fun q : V × Bool => q.1.val) heq
      have hdec : decide a.charge.upperSlot = decide b.charge.upperSlot := congrArg Prod.snd heq
      have hslot : a.charge.upperSlot ↔ b.charge.upperSlot := decide_eq_decide.mp hdec
      exact Subtype.ext (ha.symm.trans
        (congrArg OutgoingGap.upper (OutgoingGap.eq_of_same_charge hp hslot) |>.trans hb))
  have h := Fintype.card_le_of_injective label hinj
  have h2 : Fintype.card (V ⊕ (V × Bool)) = 3 * D.vertices.card := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, V, Fintype.card_coe]
    omega
  rw [Fintype.card_coe, h2] at h
  exact h

end MonotoneDrawing

end MonotoneSweep

end

open MonotoneSweep in
/-- **Planar edge bound for `x`-monotone drawings.** Let `D` be a drawing of `G` whose vertices have
pairwise distinct abscissae (`hx`) and in which every edge, oriented from its left endpoint `u` to
its right endpoint `v`, is drawn as the graph
`{(x, φ x) | (D.vertexMap u).1 ≤ x ≤ (D.vertexMap v).1}` of a function `φ` continuous on that
interval (`hmono`). If `E` is a set of edges of `G` (`hsub`) whose endpoints all lie in `t`
(`hends`) and no crossing of `D` has both of its edges in `E` (`hfree`), then `E` has at most
`3 * |t|` elements. -/
theorem monotone_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : GraphDrawing G)
    (hx : Injective fun v => (D.vertexMap v).1)
    (hmono : ∀ u v : V, ∀ h : G.Adj u v, (D.vertexMap u).1 < (D.vertexMap v).1 →
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (D.vertexMap u).1 (D.vertexMap v).1) ∧
        range (D.edgeArc h).toFun =
          (fun x => (x, φ x)) '' Icc (D.vertexMap u).1 (D.vertexMap v).1)
    (t : Finset V) (E : Finset (Sym2 V))
    (hsub : E ⊆ G.edgeFinset) (hends : ∀ e ∈ E, e.toFinset ⊆ t)
    (hfree : ∀ x ∈ D.crossings,
      CrossingDeletion.firstEdge x ∉ E ∨ CrossingDeletion.secondEdge x ∉ E) :
    E.card ≤ 3 * t.card := by
  classical
  have orient (e : ↥E) :
      ∃ u v : V, s(u, v) = e.val ∧ (D.vertexMap u).1 < (D.vertexMap v).1 := by
    let u := e.val.out.1
    let v := e.val.out.2
    have heq : s(u, v) = e.val := e.val.out_eq
    have huv : G.Adj u v :=
      SimpleGraph.mem_edgeFinset.mp (heq ▸ hsub e.property)
    rcases lt_or_gt_of_ne (fun h => huv.ne (hx h)) with h | h
    · exact ⟨u, v, heq, h⟩
    · exact ⟨v, u, Sym2.eq_swap.trans heq, h⟩
  choose left right orient using orient
  have hadj (e : ↥E) : G.Adj (left e) (right e) :=
    SimpleGraph.mem_edgeFinset.mp (by rw [(orient e).1]; exact hsub e.property :
      s(left e, right e) ∈ G.edgeFinset)
  have harc (e : ↥E) : ∃ φ : ℝ → ℝ, Continuous φ ∧
      range (D.edgeArc (hadj e)).toFun =
        (fun x => (x, φ x)) '' Icc (D.vertexMap (left e)).1 (D.vertexMap (right e)).1 := by
    obtain ⟨φ, hφ, hr⟩ := hmono _ _ (hadj e) (orient e).2
    refine ⟨IccExtend (orient e).2.le ((Icc _ _).domRestrict φ),
      continuous_IccExtend_iff.mpr hφ.domRestrict, ?_⟩
    rw [hr]
    refine image_congr fun a ha => ?_
    exact congrArg (Prod.mk a) (IccExtend_of_mem (orient e).2.le ((Icc _ _).domRestrict φ) ha).symm
  choose φ hφ hrange using harc
  have hstart (e : ↥E) : φ e (D.vertexMap (left e)).1 = (D.vertexMap (left e)).2 := by
    have hm : D.vertexMap (left e) ∈ range (D.edgeArc (hadj e)).toFun :=
      ⟨0, (D.edgeArc (hadj e)).source⟩
    rw [hrange e] at hm
    obtain ⟨y, -, hy⟩ := hm
    have h1 : y = (D.vertexMap (left e)).1 := congrArg Prod.fst hy
    subst h1
    exact congrArg Prod.snd hy
  have hfinish (e : ↥E) : φ e (D.vertexMap (right e)).1 = (D.vertexMap (right e)).2 := by
    have hm : D.vertexMap (right e) ∈ range (D.edgeArc (hadj e)).toFun :=
      ⟨1, (D.edgeArc (hadj e)).target⟩
    rw [hrange e] at hm
    obtain ⟨y, -, hy⟩ := hm
    have h1 : y = (D.vertexMap (right e)).1 := congrArg Prod.fst hy
    subst h1
    exact congrArg Prod.snd hy
  let edge (e : ↥E) : MonotoneArc :=
    { start := D.vertexMap (left e)
      finish := D.vertexMap (right e)
      forward := (orient e).2
      height := φ e
      continuous_height := hφ e
      height_start := hstart e
      height_finish := hfinish e }
  have hcurve (e : ↥E) : (edge e).curve = range (D.edgeArc (hadj e)).toFun :=
    (hrange e).symm
  have hedge : Injective edge := by
    intro e f heq
    have hl := D.vertexMap_injective (congrArg MonotoneArc.start heq)
    have hr := D.vertexMap_injective (congrArg MonotoneArc.finish heq)
    apply Subtype.ext
    rw [← (orient e).1, ← (orient f).1, hl, hr]
  have hend (e : ↥E) : left e ∈ t ∧ right e ∈ t := by
    have h := hends e e.property
    rw [← (orient e).1, Sym2.toFinset_mk_eq] at h
    exact ⟨h (Finset.mem_insert_self _ _),
      h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  let S : MonotoneDrawing :=
    { vertices := t.image D.vertexMap
      edges := Finset.univ.image edge
      endpoints := by
        intro a ha
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨Finset.mem_image_of_mem _ (hend e).1, Finset.mem_image_of_mem _ (hend e).2⟩
      vertexOnEdge := by
        intro a ha v hv hm
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hcurve e] at hm
        by_contra! h
        exact D.no_vertex_on_edge _ _ _ (hadj e)
          (fun he => h.1 (congrArg D.vertexMap he)) (fun he => h.2 (congrArg D.vertexMap he)) hm
      vertexAtIntersection := by
        intro a ha b hb hne q hqa hqb
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hcurve e] at hqa
        rw [hcurve f] at hqb
        have he : s(left e, right e) ∈ E := by rw [(orient e).1]; exact e.property
        have hf : s(left f, right f) ∈ E := by rw [(orient f).1]; exact f.property
        have hne' : s(left e, right e) ≠ s(left f, right f) := by
          rw [(orient e).1, (orient f).1]
          exact fun heq => hne (congrArg edge (Subtype.ext heq))
        obtain ⟨w, hw, _, rfl⟩ :=
          CrossingDeletion.common_endpoint_of_intersection D hfree (hadj e) (hadj f) he hf hne'
            hqa hqb
        exact Finset.mem_image_of_mem _ (hends _ he (Sym2.mem_toFinset.mpr hw))
      eq_of_endpoints := by
        intro a ha b hb hs hf
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hb
        have hl := D.vertexMap_injective hs
        have hr := D.vertexMap_injective hf
        have hef : e = f := by
          apply Subtype.ext
          rw [← (orient e).1, ← (orient f).1, hl, hr]
        rw [hef] }
  have hE : S.edges.card = E.card := by
    change (Finset.univ.image edge).card = E.card
    rw [Finset.card_image_of_injective _ hedge, Finset.card_univ, Fintype.card_coe]
  have ht : S.vertices.card = t.card := Finset.card_image_of_injective _ D.vertexMap_injective
  rw [← hE, ← ht]
  exact S.card_edges_le_three_mul

end MathlibExt.Geometry.UnitCircleIncidence
