/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Euler count of a connected multigraph

Deleting loops and identifying parallel edges preserves vertex reachability and cannot
increase the number of edges. The spanning-tree bound for the resulting simple graph
therefore applies also to the original multigraph.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

open SimpleGraph

private def endpoints (G : WeightedMultigraph) (e : Fin G.edgeCount) : Sym2 (Fin G.vertexCount) :=
  s(G.source e, G.target e)

private theorem connected_fromEdgeSet (G : WeightedMultigraph) :
    (fromEdgeSet (Set.range (endpoints G))).Connected := by
  let H := fromEdgeSet (Set.range (endpoints G))
  have forward (e : Fin G.edgeCount) : H.Reachable (G.source e) (G.target e) := by
    by_cases he : G.source e = G.target e
    · rw [he]
    · exact Adj.reachable ((fromEdgeSet_adj _).mpr ⟨⟨e, rfl⟩, he⟩)
  refine @Connected.mk _ _ ?_ ⟨⟨0, G.nonempty⟩⟩
  intro u v
  induction G.connected u v with
  | refl => exact Reachable.rfl
  | tail _ hadj ih =>
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
    · exact ih.trans (forward e)
    · exact ih.trans (forward e).symm

/-- **Euler count.** In a nonempty connected multigraph the first Betti number equals
$|E|-|V|+1$ as an integer, with loops and parallel edges counted separately. -/
public theorem WeightedMultigraph.betti_int (G : WeightedMultigraph) :
    (G.betti : ℤ) = (G.edgeCount : ℤ) - (G.vertexCount : ℤ) + 1 := by
  have h := (connected_fromEdgeSet G).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, edgeSet_fromEdgeSet] at h
  have hsub : (Set.range (endpoints G) \ Sym2.diagSet).ncard ≤
      (Set.range (endpoints G)).ncard := Set.ncard_le_ncard Set.sdiff_subset
  have hrange : (Set.range (endpoints G)).ncard ≤ G.edgeCount := by
    simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_surjective
      (Set.rangeFactorization (endpoints G)) (Set.rangeFactorization_surjective)
  change G.vertexCount ≤ (Set.range (endpoints G) \ Sym2.diagSet).ncard + 1 at h
  unfold WeightedMultigraph.betti
  omega

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
