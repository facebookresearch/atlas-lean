/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
public import Mathlib.Data.Sym.Sym2

/-! # The theta graph and the H and L expansions of cubic multigraphs -/

@[expose] public section

namespace EndpointMapMultigraph.FiniteMultigraph

/-- A connected bridgeless cubic multigraph has no loops, has degree three at each vertex,
and is connected both with all edges and after removal of each individual edge. Parallel
edges are distinct edges; deleting one does not delete the others.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §2 and Theorem 2. -/
def IsBridgelessCubic (G : FiniteMultigraph) : Prop :=
  (∀ e, G.end₁ e ≠ G.end₂ e) ∧ (∀ v, degreeWithin G.end₁ G.end₂ Finset.univ v = 3) ∧
    Nonempty G.Vertex ∧
    (∀ x y, Relation.ReflTransGen (AdjacentUsing G.end₁ G.end₂ Finset.univ) x y) ∧
    ∀ e x y, Relation.ReflTransGen (AdjacentUsing G.end₁ G.end₂ (Finset.univ.erase e)) x y

/-- A theta multigraph has two vertices and exactly three edges, each joining distinct vertices;
thus all three edges join the same two vertices.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 8(i). -/
def IsTheta (G : FiniteMultigraph) : Prop :=
  Fintype.card G.Vertex = 2 ∧ Fintype.card G.Edge = 3 ∧ ∀ e, G.end₁ e ≠ G.end₂ e

/-- The multiset of unordered endpoint pairs of the selected edges after mapping each vertex
by `ι`. Distinct edges with equal images contribute with multiplicity.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §2 (multiset of unordered pairs). -/
def pairs {W : Type*} (G : FiniteMultigraph) (ι : G.Vertex → W) (S : Finset G.Edge) :
    Multiset (Sym2 W) := S.val.map (fun e => s(ι (G.end₁ e), ι (G.end₂ e)))

/-- An H expansion picks two **distinct edge identities**, subdivides each once and joins the two
new vertices by an edge. An L expansion picks one edge, replaces it by a three-edge path and
doubles its middle edge. In either case
there are exactly two new vertices. Equality of multisets of unordered endpoint pairs accounts
for all edges, with multiplicities, up to relabelling. In H the old edges may be parallel.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §3, Figure 8(ii) and Theorem 2. -/
def IsHLExpansion (G H : FiniteMultigraph) : Prop :=
  ∃ σ : (G.Vertex ⊕ Fin 2) ≃ H.Vertex,
    let ι := fun x => σ (Sum.inl x)
    let u := σ (Sum.inr 0)
    let v := σ (Sum.inr 1)
    let E := pairs H id Finset.univ
    (∃ e f : G.Edge, e ≠ f ∧ E = pairs G ι ((Finset.univ.erase e).erase f) +
      {s(ι (G.end₁ e), u), s(u, ι (G.end₂ e)), s(ι (G.end₁ f), v), s(v, ι (G.end₂ f)), s(u, v)}) ∨
    ∃ e : G.Edge, E = pairs G ι (Finset.univ.erase e) +
      {s(ι (G.end₁ e), u), s(u, v), s(u, v), s(v, ι (G.end₂ e))}

/-- Every H or L expansion of a finite multigraph adds exactly two vertices, including when H
subdivides two parallel edges.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 8(ii). -/
theorem IsHLExpansion.card_vertex {G H : FiniteMultigraph} (h : IsHLExpansion G H) :
    Fintype.card H.Vertex = Fintype.card G.Vertex + 2 := by
  obtain ⟨σ, _⟩ := h
  simpa using (Fintype.card_congr σ).symm

end EndpointMapMultigraph.FiniteMultigraph
