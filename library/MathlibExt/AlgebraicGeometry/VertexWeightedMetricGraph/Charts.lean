/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Core
import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Topology
public import Mathlib.Topology.Order.ProjIcc

/-!
# Edge charts and their interior coordinates

Clamping the coordinate to the edge interval extends each edge chart continuously to the
real line. Away from the two endpoints, the edge and its coordinate are both unique.
-/

@[expose] public noncomputable section
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization

variable {G : WeightedMultigraph}

/-- **Extended edge chart.** Clamp the parameter to the closed edge interval, then take
its quotient class. -/
def chart (e : Fin G.edgeCount) (t : ℝ) : Realization G :=
  incl (.inr ⟨e, Set.projIcc 0 _ (G.length_pos e).le t⟩)

/-- **Continuity of the extended chart.** Clamping the parameter does not introduce
a discontinuity at either endpoint. -/
theorem chart_continuous (e : Fin G.edgeCount) : Continuous (chart e) :=
  ((presentation G).continuous_onEdge e).comp continuous_projIcc

/-- **Chart evaluation.** Inside the closed interval the chart is the original quotient map. -/
theorem chart_eq {e : Fin G.edgeCount} {t : ℝ} (h : t ∈ Set.Icc 0 (G.length e)) :
    chart e t = incl (.inr ⟨e, ⟨t, h⟩⟩) := by rw [chart, Set.projIcc_of_mem _ h]

/-- **Endpoint chart values.** The two ends of the chart are its source and target vertices. -/
theorem chart_endpoints (e : Fin G.edgeCount) : chart e 0 = incl (.inl (G.source e)) ∧
    chart e (G.length e) = incl (.inl (G.target e)) :=
  ⟨(chart_eq (left e).property).trans (left_eq e),
    (chart_eq (right e).property).trans (right_eq e)⟩

/-- **Chart distance bound.** Two in-range parameters on the same edge can be joined
with cost at most their coordinate difference. -/
theorem chart_dist_le {e : Fin G.edgeCount} {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.length e))
    (ht : t ∈ Set.Icc 0 (G.length e)) : dist (chart e s) (chart e t) ≤ |s - t| := by
  rw [chart_eq hs, chart_eq ht]
  exact (presentation G).edge_dist_le e ⟨s, hs⟩ ⟨t, ht⟩

private def tag : Realization G → Fin G.vertexCount ⊕ (Fin G.edgeCount × ℝ) :=
  descend Sum.inl (fun e s => if s.val = 0 then .inl (G.source e) else
    if s.val = G.length e then .inl (G.target e) else .inr (e, s.val))
    (fun e => by simp [left]) (fun e => by simp [right, (G.length_pos e).ne'])

/-- **Distinct vertices.** The quotient map restricted to the original vertices is injective. -/
theorem vertex_injective (G : WeightedMultigraph) :
    Function.Injective (fun v : Fin G.vertexCount => incl (.inl v)) := fun _ _ h =>
  Sum.inl.inj (congrArg tag h)

/-- **Interior is not a vertex.** A strictly interior parameter of a chart never represents
an original vertex. -/
theorem chart_ne_vertex {e : Fin G.edgeCount} {s : ℝ} (hs : s ∈ Set.Ioo 0 (G.length e))
    (v : Fin G.vertexCount) : chart e s ≠ incl (.inl v) := by
  intro h
  rw [chart_eq ⟨hs.1.le, hs.2.le⟩] at h
  have ht := congrArg tag h
  simp [tag, descend, incl, hs.1.ne', hs.2.ne] at ht

/-- **Uniqueness of an interior chart coordinate.** Equal points with interior parameters
have the very same edge index and the very same parameter. -/
theorem chart_unique {e j : Fin G.edgeCount} {s t : ℝ} (hs : s ∈ Set.Ioo 0 (G.length e))
    (ht : t ∈ Set.Ioo 0 (G.length j)) (h : chart e s = chart j t) : (e, s) = (j, t) := by
  rw [chart_eq ⟨hs.1.le, hs.2.le⟩, chart_eq ⟨ht.1.le, ht.2.le⟩] at h
  have ht' := congrArg tag h
  simpa [tag, descend, incl, hs.1.ne', hs.2.ne, ht.1.ne', ht.2.ne] using ht'

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization
