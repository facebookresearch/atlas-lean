/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Orient
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Subdivision

/-!
# Suppressing a bivalent vertex

In a finite connected interval presentation, a bivalent vertex can be suppressed whenever
another vertex remains. The new presentation has the same metric space and loses exactly
the suppressed vertex. Its merged edge may be a loop.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation
variable {G : WeightedMultigraph} {X : Type} [MetricSpace X] (R : CorePresentation G X)

/-- **Suppression of a bivalent vertex.** Provided another vertex remains, deleting a
bivalent vertex gives a presentation on the same space with precisely that mark removed. -/
public theorem suppress_vertex (v u : Fin G.vertexCount) (hu : u ≠ v)
    (hc : Nat.card (HalfEdge G v) = 2) : ∃ (H : WeightedMultigraph) (Q : CorePresentation H X),
      Q.vertices = R.vertices \ {R.mark v} := by
  classical
  obtain ⟨a, b, hab, hall⟩ := incidences_of_bivalent hc hu
  let V := List.ofFn R.mark
  let w := R.mark v
  let W := V.erase w
  have hw : w ∈ V := List.mem_ofFn.mpr ⟨v, rfl⟩
  have wm (j : Fin G.vertexCount) (hj : j ≠ v) : R.mark j ∈ W :=
    (List.mem_erase_of_ne (R.mark_injective.ne hj)).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hn : W ≠ [] := fun he => by simpa [he] using wm u hu
  let E := List.ofFn R.edgeArc
  let Ea := E.erase (R.edgeArc a.edge)
  let F := Ea.erase (R.edgeArc b.edge)
  have hE (i : Fin G.edgeCount) : R.edgeArc i ∈ E := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hb : R.edgeArc b.edge ∈ Ea :=
    (List.mem_erase_of_ne (R.edgeArc_injective.ne hab.symm)).mpr (hE b.edge)
  have he : E.Perm (R.edgeArc a.edge :: R.edgeArc b.edge :: F) :=
    (List.perm_cons_erase (hE a.edge)).trans (.cons _ (List.perm_cons_erase hb))
  have C := R.orient_pair a b (R.chartCover.perm (List.perm_cons_erase hw) he)
  let A := R.incoming a
  let B := R.outgoing b
  have hA : A.pt A.len = w := (R.incoming_ends a).2
  have hj : A.pt A.len = B.pt 0 := hA.trans (R.outgoing_ends b).1.symm
  have cnew : ChartCover W (A.splice B :: F) :=
    (ChartCover.splice_iff (V := W) (E := F) hj).mpr (hA.symm ▸ C)
  have hnodup : E.Nodup := List.nodup_ofFn.mpr R.edgeArc_injective
  have hnA : R.edgeArc a.edge ∉ Ea := hnodup.not_mem_erase
  have hnB : R.edgeArc b.edge ∉ F := (hnodup.erase _).not_mem_erase
  have hends : ∀ K ∈ A.splice B :: F, K.pt 0 ∈ W ∧ K.pt K.len ∈ W := by
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · rw [(A.splice_ends B hj).1, (A.splice_ends B hj).2,
        (R.incoming_ends a).1, (R.outgoing_ends b).2]
      exact ⟨wm _ (a.other_ne hc hu), wm _ (b.other_ne hc hu)⟩
    · have hk' : K ∈ Ea := List.erase_subset hK
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.erase_subset hk' : K ∈ E)
      have hk (d : HalfEdge G v) : k ≠ d.edge := by
        rcases hall d with rfl | rfl
        · exact fun h => hnA (h ▸ hk')
        · exact fun h => hnB (h ▸ hK)
      have hs : G.source k ≠ v := fun h => hk (.inl ⟨k, h⟩) rfl
      have ht : G.target k ≠ v := fun h => hk (.inr ⟨k, h⟩) rfl
      rw [(R.arc_ends k).1, (R.arc_ends k).2]
      exact ⟨wm _ hs, wm _ ht⟩
  obtain ⟨H, Q, hQ⟩ := cnew.presents hn hends
  refine ⟨H, Q, hQ.trans ?_⟩
  ext x
  change x ∈ V.erase w ↔ x ∈ R.vertices ∧ x ≠ w
  by_cases h : x = w
  · subst x
    simp [(List.nodup_ofFn.mpr R.mark_injective).not_mem_erase (a := w), V]
  · rw [List.mem_erase_of_ne h, and_iff_left h]
    exact List.mem_ofFn

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation
