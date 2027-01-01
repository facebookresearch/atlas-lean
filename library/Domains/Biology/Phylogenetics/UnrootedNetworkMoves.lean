/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Moves on leaf-labelled unrooted phylogenetic networks

The same local moves apply to different spaces of networks. The predicates take the underlying
finite graphs and their label maps: the caller chooses the class of admissible endpoints.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.UnrootedNetwork

/-- For finite simple graphs `G,H` with vertex labels given by `leaf,leaf'` on the same taxon set,
there is a nearest-neighbour interchange from `G` to `H` if there is a path `a,b,c,d` of four
distinct vertices of `G` with cubic middle vertices, neither `ac` nor `bd` is an edge, and
replacing `ab,cd` by `ac,bd` gives a graph isomorphic to `H` by an isomorphism preserving each
label. For binary networks the middle vertices of such a path are necessarily cubic.

Sources: A. Francis, K. T. Huber, V. Moulton and T. Wu, *Bounds for phylogenetic network space
metrics*, doi:10.1007/s00285-017-1171-0; M. Fischer and A. Francis, *The space of tree-based
phylogenetic networks*, arXiv:1910.05679, Definition 2.2. -/
def IsNNIStep {X : Type*} {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (leaf : X → Fin n) (leaf' : X → Fin m) : Prop :=
  ∃ a b c d : Fin n,
    [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    (G.neighborSet b).ncard = 3 ∧ (G.neighborSet c).ncard = 3 ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
    ∃ e : (G.deleteEdges {s(a, b), s(c, d)} ⊔ SimpleGraph.fromEdgeSet {s(a, c), s(b, d)}) ≃g H,
      ∀ x, e (leaf x) = leaf' x

/-- For finite simple graphs `G,H` with label maps `leaf,leaf'` on the same taxon set, a triangle
expansion from `G` to `H` is specified by its inverse contraction `f`. The fibre over a cubic
vertex of `G` has three pairwise adjacent vertices; each other fibre is a singleton. Distinct
vertices of `G` are adjacent exactly when their fibres are joined by an edge of `H`, and `f`
preserves every label. For binary phylogenetic networks, the three triangle vertices have one
external edge apiece and the cubic vertex has three distinct neighbours, so contraction creates
neither loops nor parallel edges in the resulting network.

Sources: A. Francis, K. T. Huber, V. Moulton and T. Wu, *Bounds for phylogenetic network space
metrics*, doi:10.1007/s00285-017-1171-0; M. Fischer and A. Francis, *The space of tree-based
phylogenetic networks*, arXiv:1910.05679, §2 (triangle blow-up and collapse). -/
def IsTriangleExpansion {X : Type*} {n m : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin m)) (leaf : X → Fin n) (leaf' : X → Fin m) : Prop :=
  ∃ v : Fin n, (G.neighborSet v).ncard = 3 ∧ ∃ f : Fin m → Fin n,
    (f ⁻¹' {v}).ncard = 3 ∧ (∀ w, w ≠ v → ∃! z, f z = w) ∧
    (∀ a b, f a = v → f b = v → a ≠ b → H.Adj a b) ∧
    (∀ u w, G.Adj u w ↔ u ≠ w ∧ ∃ a b, f a = u ∧ f b = w ∧ H.Adj a b) ∧
    ∀ x, f (leaf' x) = leaf x

end Domains.Biology.Phylogenetics.UnrootedNetwork
