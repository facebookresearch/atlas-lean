/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Radial

/-!
# The metric core

For a strictly interior point, a positive cutoff no larger than either endpoint distance
gives a gauge that vanishes only at its center. Vertex gauges separate distinct vertices,
so infimal path length is a metric on the endpoint quotient.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization

variable {G : WeightedMultigraph}

/-- **Representatives of core points.** Every point is represented by a vertex or by a
strictly interior coordinate of an edge. -/
public theorem cases_point (x : Realization G) : (∃ v, x = incl (.inl v)) ∨
    ∃ (e : Fin G.edgeCount) (t : EdgeInterval G e),
      0 < t.val ∧ t.val < G.length e ∧ x = incl (.inr ⟨e, t⟩) := by
  induction x using Quot.inductionOn with
  | _ a =>
    rcases a with v | ⟨e,t⟩
    · exact Or.inl ⟨v, rfl⟩
    · rcases t.property.1.eq_or_lt with h | h
      · have he : t = left e := Subtype.ext h.symm
        subst t
        exact Or.inl ⟨_, left_eq e⟩
      rcases t.property.2.eq_or_lt with k | k
      · have he : t = right e := Subtype.ext k
        subst t
        exact Or.inl ⟨_, right_eq e⟩
      · exact Or.inr ⟨e, t, h, k, rfl⟩

private theorem interior_separates (e : Fin G.edgeCount) (t : EdgeInterval G e)
    (ht : 0 < t.val) (ht' : t.val < G.length e) (y : Realization G)
    (h : pathDist (incl (.inr ⟨e, t⟩)) y = 0) : incl (.inr ⟨e,t⟩) = y := by
  let c := min t.val (G.length e - t.val)
  have hc : 0 < c := lt_min ht (sub_pos.mpr ht')
  let f := interiorGauge e t.val c (min_le_left ..) (min_le_right ..) ht.le
  have hcenter : f (incl (.inr ⟨e,t⟩)) = 0 := by
    change (if e = e then min c |t.val - t.val| else c) = 0
    simp [hc.le]
  have hzero : f y = 0 :=
    (dist_le_zero.mp ((interiorGauge_bound e _ c _ _ ht.le _ _).trans h.le)).symm.trans hcenter
  induction y using Quot.inductionOn with
  | _ a =>
    rcases a with v | ⟨j,s⟩
    · change c = 0 at hzero
      exact (hc.ne' hzero).elim
    · change (if j = e then min c |s.val - t.val| else c) = 0 at hzero
      split at hzero
      next hje =>
        subst j
        have he : s = t := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (by
          by_contra hn
          exact (lt_min hc (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn))).ne' hzero)))
        subst s
        rfl
      next => exact (hc.ne' hzero).elim

/-- **Separation by path length.** Infimal length zero identifies only equal points,
even for loops and parallel edges. -/
public theorem eq_of_pathDist_zero {x y : Realization G} (h : pathDist x y = 0) : x = y := by
  rcases cases_point x with ⟨v, rfl⟩ | ⟨e,t,ht,ht',rfl⟩
  · rcases cases_point y with ⟨w, rfl⟩ | ⟨e,t,ht,ht',rfl⟩
    · obtain ⟨c, hc, hcL⟩ := exists_clearance G
      have hv := dist_le_zero.mp ((vertexGauge_bound v c hc.le hcL _ _).trans h.le)
      change label v c v = label v c w at hv
      by_cases he : w = v
      · rw [he]
      · simp [label, he, hc.ne] at hv
    · apply Eq.symm
      apply interior_separates e t ht ht'
      exact ((pathPseudoMetric G).dist_comm _ _).trans h
  · exact interior_separates e t ht ht' _ h

/-- **Core metric.** The distance on the endpoint quotient is infimal segment-path length. -/
public noncomputable instance metric : MetricSpace (Realization G) :=
  { pathPseudoMetric G with eq_of_dist_eq_zero := eq_of_pathDist_zero }

/-- **Canonical core presentation.** The quotient of the closed edge intervals by endpoint
gluing, with its shortest-path metric, presents the given multigraph. -/
@[expose] public noncomputable def presentation (G : WeightedMultigraph) :
    CorePresentation G (Realization G) where
  quotient := incl
  onto x := Quot.inductionOn x fun a => ⟨a, rfl⟩
  fibers _ _ := fibers
  shortest_path _ _ := rfl
  path_exists := path_exists

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization
