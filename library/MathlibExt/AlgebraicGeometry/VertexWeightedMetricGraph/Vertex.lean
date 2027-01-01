/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Charts
import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Components

/-!
# Valence at a vertex

Each incident end of an edge supplies one arm to a sufficiently small ball. The two
ends of a loop index distinct arms. The vertex gauge characterizes the ball before its
arms are counted as connected components.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

/-- **Incident ends.** An incident half-edge is either a source incidence or a target
incidence. A loop contributes one of each. -/
public abbrev HalfEdge (G : WeightedMultigraph) (v : Fin G.vertexCount) :=
  {e : Fin G.edgeCount // G.source e = v} ⊕ {e : Fin G.edgeCount // G.target e = v}

namespace Realization
open Set
variable {G : WeightedMultigraph} (v : Fin G.vertexCount)

/-- **Incident arm coordinate.** A source incidence uses the forward chart, and a target
incidence uses the reversed chart. -/
@[expose] public noncomputable def arm : HalfEdge G v → ℝ → Realization G
  | .inl e => chart e.val
  | .inr e => fun t => chart e.val (G.length e.val - t)

private theorem gauge_le_vertex {c : ℝ} (hc : 0 ≤ c) (hcL : ∀ e, c ≤ G.length e)
    (y : Realization G) : vertexGauge v c hc hcL y ≤ dist y (incl (.inl v)) := by
  let f := vertexGauge v c hc hcL
  have hx : f (incl (.inl v)) = 0 := by change label v c v = 0; simp [label]
  calc
    _ ≤ |f y| := le_abs_self _
    _ = dist (f y) (f (incl (.inl v))) := by rw [hx, Real.dist_eq, sub_zero]
    _ ≤ _ := vertexGauge_bound ..

/-- **Radial distance on a vertex arm.** At radii less than a quarter of every edge length,
the outward coordinate is the distance from the vertex. -/
public theorem arm_dist {c r : ℝ} (hc : 0 < c) (hcL : ∀ e, c ≤ G.length e) (hr : r < c / 4)
    (i : HalfEdge G v) {t : ℝ} (ht : t ∈ Icc 0 r) : dist (arm v i t) (incl (.inl v)) = t := by
  obtain ⟨h0, ht⟩ := ht
  have htc : t ≤ c := by linarith
  rcases i with ⟨e, he⟩ | ⟨e, he⟩
  · have hm : t ∈ Icc 0 (G.length e) := ⟨h0, htc.trans (hcL e)⟩
    change dist (chart e t) (incl (.inl v)) = t
    apply le_antisymm
    · rw [← he, ← (chart_endpoints e).1]
      simpa [left, abs_of_nonneg h0] using chart_dist_le hm (left e).property
    · have hb := gauge_le_vertex v hc.le hcL (chart e t)
      rw [chart_eq hm] at hb ⊢
      change min c (min (label v c (G.source e) + t)
        (label v c (G.target e) + (G.length e - t))) ≤ _ at hb
      have hs : label v c (G.source e) = 0 := by simp [label, he]
      have hp : 0 ≤ label v c (G.target e) := by unfold label; split <;> positivity
      have hmin : t ≤ label v c (G.target e) + (G.length e - t) := by linarith [hcL e]
      simpa only [hs, zero_add, min_eq_left hmin, min_eq_right htc] using hb
  · have hm : G.length e - t ∈ Icc 0 (G.length e) := ⟨by linarith [hcL e], by linarith⟩
    change dist (chart e (G.length e - t)) (incl (.inl v)) = t
    apply le_antisymm
    · rw [← he, ← (chart_endpoints e).2]
      simpa [right, abs_of_nonneg h0] using chart_dist_le hm (right e).property
    · have hb := gauge_le_vertex v hc.le hcL (chart e (G.length e - t))
      rw [chart_eq hm] at hb ⊢
      change min c (min (label v c (G.source e) + (G.length e - t))
        (label v c (G.target e) + (G.length e - (G.length e - t)))) ≤ _ at hb
      have hs : label v c (G.target e) = 0 := by simp [label, he]
      have hp : 0 ≤ label v c (G.source e) := by unfold label; split <;> positivity
      have hmin : t ≤ label v c (G.source e) + (G.length e - t) := by linarith [hcL e]
      simpa only [hs, zero_add, sub_sub_cancel, min_eq_right hmin, min_eq_right htc] using hb

private theorem arm_disjoint {c r : ℝ} (hc : 0 < c) (hcL : ∀ e, c ≤ G.length e) (hr : r < c / 4)
    {i j : HalfEdge G v} {s t : ℝ} (hs : s ∈ Ioo 0 r) (ht : t ∈ Ioo 0 r)
    (h : arm v i s = arm v j t) : i = j := by
  have H (e : Fin G.edgeCount) {t : ℝ} (ht : t ∈ Ioo 0 r) : t ∈ Ioo 0 (G.length e) :=
    ⟨ht.1, by linarith [ht.2, hcL e]⟩
  have H' (e : Fin G.edgeCount) {t : ℝ} (ht : t ∈ Ioo 0 r) : G.length e - t ∈ Ioo 0 (G.length e) :=
    ⟨sub_pos.mpr (H e ht).2, sub_lt_self _ ht.1⟩
  rcases i with ⟨e, h₁⟩ | ⟨e, h₁⟩ <;> rcases j with ⟨k, h₂⟩ | ⟨k, h₂⟩
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst (chart_unique (H e hs) (H k ht) h)))
  · have eq := chart_unique (H e hs) (H' k ht) h
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exfalso
    linarith [hs.2, ht.2, hcL e]
  · have eq := chart_unique (H' e hs) (H k ht) h
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exfalso
    linarith [hs.2, ht.2, hcL e]
  · exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst (chart_unique (H' e hs) (H' k ht) h)))

private theorem arm_cover {c r : ℝ} (hc : 0 < c) (hcL : ∀ e, c ≤ G.length e) (hr : r < c / 4)
    (y : Realization G) (hy : y ∈ Metric.ball (incl (.inl v)) r \ {incl (.inl v)}) :
    ∃ i, y ∈ arm v i '' Ioo 0 r := by
  have hrc : r < c := by linarith
  have hb := (gauge_le_vertex v hc.le hcL y).trans_lt (Metric.mem_ball.mp hy.1)
  rcases cases_point y with ⟨w, rfl⟩ | ⟨e, s, hs, hs', rfl⟩
  · change label v c w < r at hb
    by_cases hw : w = v
    · subst w
      exact (hy.2 rfl).elim
    · simp [label, hw, hrc.not_gt] at hb
  · change min c (min (label v c (G.source e) + s.val)
      (label v c (G.target e) + (G.length e - s.val))) < r at hb
    rcases min_lt_iff.mp ((min_lt_iff.mp hb).resolve_left hrc.not_gt) with h | h
    · have he : G.source e = v := by
        by_contra hne
        simp [label, hne] at h
        linarith
      refine ⟨.inl ⟨e, he⟩, s.val, ⟨hs, ?_⟩, chart_eq s.property⟩
      simpa [label, he] using h
    · have he : G.target e = v := by
        by_contra hne
        simp [label, hne] at h
        linarith
      refine ⟨.inr ⟨e, he⟩, G.length e - s.val, ⟨sub_pos.mpr hs', ?_⟩, ?_⟩
      · simpa [label, he] using h
      · change chart e (G.length e - (G.length e - s.val)) = _
        rw [sub_sub_cancel]
        exact chart_eq s.property

/-- **Valence at a vertex.** The number of components of a sufficiently small punctured
ball is the number of incident half-edges. This counts loops twice and gives zero at an
isolated vertex. -/
public theorem vertex_valence (v : Fin G.vertexCount) :
    HasValence _ (incl (.inl v)) (Nat.card (HalfEdge G v)) := by
  obtain ⟨c, hc, hcL⟩ := exists_clearance G
  refine ⟨c / 4, by positivity, fun r hr hr' => ?_⟩
  apply count_star _ hr (arm v)
  · rintro (i | i)
    · exact chart_continuous i.val
    · exact (chart_continuous i.val).comp (continuous_const.sub continuous_id)
  · exact fun i _ ht => arm_dist v hc hcL hr' i ht
  · exact fun hs ht => arm_disjoint v hc hcL hr' hs ht
  · exact arm_cover v hc hcL hr'

end Realization
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
