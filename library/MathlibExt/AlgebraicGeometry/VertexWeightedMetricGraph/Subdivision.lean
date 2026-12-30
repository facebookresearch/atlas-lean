/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.ListMoves
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.PresentationCharts

/-!
# Subdivision at one marked point

A point not already marked is strictly interior to one edge. Cutting that edge adds its
point as a vertex, preserves the endpoint conditions, and leaves the same metric space.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

/-- **Outer endpoints of a splice.** The endpoints of the concatenation are the initial
point of the first arc and the final point of the second. -/
public theorem Arc.splice_ends {X : Type} (A B : Arc X) (hj : A.pt A.len = B.pt 0) :
    (A.splice B).pt 0 = A.pt 0 ∧ (A.splice B).pt (A.splice B).len = B.pt B.len := by
  refine ⟨A.splice_left B A.pos.le, ?_⟩
  change (A.splice B).pt (A.len + B.len) = B.pt B.len
  rw [A.splice_right B hj (le_add_of_nonneg_right B.pos.le), add_sub_cancel_left]

namespace CorePresentation
variable {G : WeightedMultigraph} {X : Type} [MetricSpace X] (R : CorePresentation G X)

/-- **Subdivision at one point.** Any point can be added to the vertex set, without
changing the metric space presented by the intervals. -/
public theorem insert_point (x : X) : ∃ (H : WeightedMultigraph) (Q : CorePresentation H X),
    Q.vertices = insert x R.vertices := by
  classical
  by_cases hx : x ∈ R.vertices
  · exact ⟨G, R, (Set.insert_eq_of_mem hx).symm⟩
  obtain ⟨e, t, ht, htx⟩ := R.open_chart_of_not_vertex hx
  let V := List.ofFn R.mark
  let E := List.ofFn R.edgeArc
  have hE : R.edgeArc e ∈ E := List.mem_ofFn.mpr ⟨e, rfl⟩
  let rest := E.erase (R.edgeArc e)
  have old : ChartCover V (R.edgeArc e :: rest) :=
    R.chartCover.perm (.refl _) (List.perm_cons_erase hE)
  obtain ⟨A, B, hA, hB, hab⟩ := (R.edgeArc e).cut ht
  have hj := hA.trans hB.symm
  rw [← hab] at old
  have newC := (ChartCover.splice_iff (V := V) (E := rest) hj).mp old
  have hm : A.pt A.len = x := hA.trans htx
  rw [hm] at newC
  have outer := A.splice_ends B hj
  rw [hab] at outer
  have ends (j : Fin G.edgeCount) :
      (R.edgeArc j).pt 0 ∈ V ∧ (R.edgeArc j).pt (R.edgeArc j).len ∈ V :=
    ⟨List.mem_ofFn.mpr ⟨_, (R.arc_ends j).1.symm⟩, List.mem_ofFn.mpr ⟨_, (R.arc_ends j).2.symm⟩⟩
  have H : ∀ K ∈ A :: B :: rest, K.pt 0 ∈ x :: V ∧ K.pt K.len ∈ x :: V := by
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact ⟨List.mem_cons_of_mem _ (outer.1 ▸ (ends e).1), hm ▸ List.mem_cons_self⟩
    rcases List.mem_cons.mp hK with rfl | hK
    · exact ⟨(hB.trans htx) ▸ List.mem_cons_self, List.mem_cons_of_mem _ (outer.2 ▸ (ends e).2)⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.erase_subset hK : K ∈ E)
      exact ⟨List.mem_cons_of_mem _ (ends j).1, List.mem_cons_of_mem _ (ends j).2⟩
  obtain ⟨H, Q, hQ⟩ := newC.presents (by simp) H
  refine ⟨H, Q, hQ.trans ?_⟩
  ext y
  exact List.mem_cons.trans (or_congr_right List.mem_ofFn)

end CorePresentation
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
