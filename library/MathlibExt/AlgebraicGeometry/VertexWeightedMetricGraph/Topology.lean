/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Quotient
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Topology of a presented metric graph

The coordinate maps from the compact edge intervals are distance nonincreasing.
Their images together with the vertices cover the space; chaining their paths gives
path-connectedness.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation

variable {G : WeightedMultigraph} {X : Type} [MetricSpace X] (R : CorePresentation G X)

/-- **Edge coordinate map.** A coordinate in the closed edge interval maps to its point in
the presented metric graph. -/
@[expose] public def onEdge (e : Fin G.edgeCount) (s : Set.Icc 0 (G.length e)) : X :=
  R.quotient (.inr ⟨e, s⟩)

/-- **Edge map distance bound.** On one edge, endpoint identifications can shorten but
cannot lengthen the distance between two coordinates. -/
public theorem edge_dist_le (e : Fin G.edgeCount) (s t : Set.Icc 0 (G.length e)) :
    dist (R.onEdge e s) (R.onEdge e t) ≤ |s.val - t.val| := by
  rw [R.shortest_path]
  apply csInf_le ⟨0, fun _ h => Travel.nonneg Realization.step_nonneg h⟩
  change Travel _ _ _ _
  exact Travel.single ⟨e, s, t, rfl, rfl, rfl⟩

/-- **Continuity of edge coordinates.** Every closed edge interval maps continuously
into the presented metric space. -/
public theorem continuous_onEdge (e : Fin G.edgeCount) : Continuous (R.onEdge e) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using
      R.edge_dist_le e s t).continuous

/-- **Compactness of the core.** A finite union of compact edge images and a finite vertex
set covers the whole space, including when there are no edges. -/
public theorem compactSpace (R : CorePresentation G X) : CompactSpace X := by
  have he := isCompact_iUnion (fun e => isCompact_range (R.continuous_onEdge e))
  have hv : R.vertices.Finite := Set.finite_range _
  refine ⟨?_⟩
  convert hv.isCompact.union he using 1
  symm
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨v | ⟨e, t⟩, rfl⟩ := R.onto x
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨e, t, rfl⟩)

/-- **Path-connectedness of the core.** Each combinatorial segment can be traversed by
a continuous path in its interval. Concatenating these paths joins any two points. -/
public theorem pathConnectedSpace (R : CorePresentation G X) : PathConnectedSpace X := by
  refine ⟨⟨R.quotient (.inl ⟨0, G.nonempty⟩)⟩, fun x y => ?_⟩
  obtain ⟨_, h⟩ := R.path_exists x y
  induction h with
  | nil => exact Joined.refl _
  | cons h _ ih =>
    obtain ⟨e,s,t,rfl,rfl,_⟩ := h
    have he := (convex_Icc (0 : ℝ) (G.length e)).isPathConnected
      (Set.nonempty_Icc.mpr (G.length_pos e).le)
    exact ((isPathConnected_iff_pathConnectedSpace.mp he).joined s t |>.map
      (R.continuous_onEdge e)).trans ih

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation
