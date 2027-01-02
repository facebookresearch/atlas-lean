/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Bivalent
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.PresentationCharts
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.ListMoves

/-!
# Orienting the two arcs at a vertex

The arc of a given incidence can be traversed towards the vertex or away from it.
These choices determine which endpoint survives after suppression.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
namespace HalfEdge
variable {G : WeightedMultigraph} {v : Fin G.vertexCount}

/-- **Opposite endpoint.** An incidence at the source has the target as its opposite
endpoint, and conversely. -/
@[expose] public def other : HalfEdge G v → Fin G.vertexCount
  | .inl e => G.target e.val
  | .inr e => G.source e.val

/-- **Opposite endpoint survives suppression.** At a bivalent vertex of a graph with a
second vertex, the other endpoint of each incident edge differs from the vertex. -/
public theorem other_ne (i : HalfEdge G v) (hc : Nat.card (HalfEdge G v) = 2)
    {u : Fin G.vertexCount} (hu : u ≠ v) : i.other ≠ v := by
  rcases i with ⟨e, h⟩ | ⟨e, h⟩
  · exact no_loop_of_bivalent hc hu h
  · exact fun h' => no_loop_of_bivalent hc hu h' h

end HalfEdge
namespace CorePresentation
variable {G : WeightedMultigraph} {X : Type} [MetricSpace X] (R : CorePresentation G X)
variable {v : Fin G.vertexCount}

/-- **Incoming parametrization.** Orient the incident edge so its last parameter marks
the distinguished vertex. -/
@[expose] public noncomputable def incoming : HalfEdge G v → Arc X
  | .inl e => (R.edgeArc e.val).flip
  | .inr e => R.edgeArc e.val

/-- **Outgoing parametrization.** Orient the incident edge so its first parameter marks
the distinguished vertex. -/
@[expose] public noncomputable def outgoing : HalfEdge G v → Arc X
  | .inl e => R.edgeArc e.val
  | .inr e => (R.edgeArc e.val).flip

/-- **Incoming endpoints.** The incoming arc runs from the opposite vertex to the
vertex of the incidence. -/
public theorem incoming_ends (i : HalfEdge G v) : (R.incoming i).pt 0 = R.mark i.other ∧
    (R.incoming i).pt (R.incoming i).len = R.mark v := by
  rcases i with ⟨e, he⟩ | ⟨e, he⟩
  · simpa only [incoming, Arc.flip, sub_zero, sub_self, HalfEdge.other, ← he] using
      (R.arc_ends e).symm
  · exact ⟨(R.arc_ends e).1, he ▸ (R.arc_ends e).2⟩

/-- **Outgoing endpoints.** The outgoing arc runs from the vertex of the incidence to
the opposite vertex. -/
public theorem outgoing_ends (i : HalfEdge G v) : (R.outgoing i).pt 0 = R.mark v ∧
    (R.outgoing i).pt (R.outgoing i).len = R.mark i.other := by
  rcases i with ⟨e, he⟩ | ⟨e, he⟩
  · exact ⟨he ▸ (R.arc_ends e).1, (R.arc_ends e).2⟩
  · simpa only [outgoing, Arc.flip, sub_zero, sub_self, HalfEdge.other, ← he] using
      (R.arc_ends e).symm

/-- **Orienting two charts.** Orienting the first edge inward and the second outward
preserves the chart list certificate. -/
public theorem orient_pair (a b : HalfEdge G v) {V : List X} {F : List (Arc X)}
    (h : ChartCover V (R.edgeArc a.edge :: R.edgeArc b.edge :: F)) :
    ChartCover V (R.incoming a :: R.outgoing b :: F) := by
  have h₁ : ChartCover V (R.incoming a :: R.edgeArc b.edge :: F) := by
    cases a with
    | inl a => exact h.flip_head _
    | inr a => exact h
  have h₂ := h₁.perm (.refl _) (.swap _ _ _)
  have h₃ : ChartCover V (R.outgoing b :: R.incoming a :: F) := by
    cases b with
    | inl b => exact h₂
    | inr b => exact h₂.flip_head _
  exact h₃.perm (.refl _) (.swap _ _ _)

end CorePresentation
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
