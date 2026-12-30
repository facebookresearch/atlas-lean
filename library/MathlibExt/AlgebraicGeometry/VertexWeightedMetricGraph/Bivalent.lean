/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Vertex

/-!
# The two incidences at a removable vertex

A loop already uses two incidences. If those are the only incidences at its vertex,
no walk starting there can reach a different vertex. In particular, suppressing a
bivalent vertex while retaining another vertex always joins two distinct edges.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

variable {G : WeightedMultigraph} {v : Fin G.vertexCount}

/-- **Underlying edge of an incidence.** Forget whether the edge meets the vertex at its
source or at its target. -/
@[expose] public def HalfEdge.edge : HalfEdge G v → Fin G.edgeCount :=
  Sum.elim Subtype.val Subtype.val

private theorem only_two {A : Type} (hc : Nat.card A = 2) (a b : A) (hab : a ≠ b) (d : A) :
    d = a ∨ d = b := by
  by_cases h : d = a
  · exact Or.inl h
  · obtain ⟨z, _, hz⟩ := (Nat.card_eq_two_iff' a).mp hc
    exact Or.inr ((hz d h).trans (hz b hab.symm).symm)

/-- **A bivalent loop is isolated.** A vertex with two incident ends cannot support a
loop in a connected graph that has a second vertex. -/
public theorem no_loop_of_bivalent (hc : Nat.card (HalfEdge G v) = 2)
    {u : Fin G.vertexCount} (hu : u ≠ v) {e : Fin G.edgeCount} (hs : G.source e = v) :
    G.target e ≠ v := by
  intro ht
  let a : HalfEdge G v := .inl ⟨e, hs⟩
  let b : HalfEdge G v := .inr ⟨e, ht⟩
  have hall (d : HalfEdge G v) : d.edge = e := by
    rcases only_two hc a b (by simp [a, b]) d with h | h <;> rw [h] <;> rfl
  have walk := G.connected v u
  apply hu
  clear hu
  induction walk with
  | refl => rfl
  | tail _ adj ih =>
    obtain ⟨j, ⟨hj, hj'⟩ | ⟨hj', hj⟩⟩ := adj
    · have he : j = e := hall (.inl ⟨j, hj.trans ih⟩)
      exact hj'.symm.trans (he ▸ ht)
    · have he : j = e := hall (.inr ⟨j, hj.trans ih⟩)
      exact hj'.symm.trans (he ▸ hs)

/-- **Two distinct edges at a suppressible vertex.** If a bivalent vertex is not the only
vertex, its two incidences are on distinct edges and exhaust every incidence there. -/
public theorem incidences_of_bivalent (hc : Nat.card (HalfEdge G v) = 2)
    {u : Fin G.vertexCount} (hu : u ≠ v) :
    ∃ a b : HalfEdge G v, a.edge ≠ b.edge ∧ ∀ d, d = a ∨ d = b := by
  obtain ⟨a, b, hab, _⟩ := Nat.card_eq_two_iff.mp hc
  refine ⟨a, b, ?_, only_two hc a b hab⟩
  intro he
  rcases a with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases b with ⟨j, h'⟩ | ⟨j, h'⟩ <;>
    change e = j at he <;> subst j
  · exact hab rfl
  · exact no_loop_of_bivalent hc hu h h'
  · exact no_loop_of_bivalent hc hu h' h
  · exact hab rfl

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
