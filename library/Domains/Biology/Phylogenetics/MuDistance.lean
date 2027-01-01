/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import MathlibExt.Combinatorics.Digraph.PathsBetween
public import Mathlib.Data.Fintype.Pi

/-!
# μ-vectors, μ-representations and the μ-distance of phylogenetic networks

Networks are leaf-labelled rooted digraphs (`LeafLabelled m n`): vertices `Fin m`, a root, and
leaves (the sinks) labelled bijectively by `Fin n`, with index `i` representing taxon `i + 1`.
The μ-vector of a vertex counts its directed paths (`Digraph.pathsBetween`) to each leaf, the
μ-representation is the multiset of the μ-vectors of all vertices, and the μ-distance is the
size of the symmetric difference of two μ-representations.

## Main definitions

* `muVector`: the numbers of directed paths from a vertex to each leaf.
* `muRepresentation`: the multiset of the μ-vectors of all vertices.
* `muDistance`: the size of the multiset symmetric difference of two μ-representations.

## References

* [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
  tree-sibling phylogenetic networks* (§§3, 5)][cardona2008distance]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.MuDistance

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (LeafLabelled)

variable {m n : ℕ}

/-- **μ-vector of a vertex.** For a leaf-labelled network `N` with leaves labelled by `Fin n`
and a vertex `u`, the vector $\mu(u) = (m_1(u), \ldots, m_n(u)) \in \mathbb{N}^n$ whose entry
$m_i(u)$ is the number of distinct directed paths from `u` to the leaf labelled `i`.

Source: [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
tree-sibling phylogenetic networks* (§3)][cardona2008distance]. -/
noncomputable def muVector (N : LeafLabelled m n) (u : Fin m) : Fin n → ℕ :=
  fun i => (N.val.1.pathsBetween u (N.val.2.2 i)).card

/-- **μ-representation of a network.** The multiset $\mu(N)$ of the μ-vectors of all vertices
of `N`, each vertex counted once.

Source: [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
tree-sibling phylogenetic networks* (§3)][cardona2008distance]. -/
noncomputable def muRepresentation (N : LeafLabelled m n) : Multiset (Fin n → ℕ) :=
  Finset.univ.val.map (muVector N)

/-- **μ-distance.** For networks $N_1, N_2$ on the same `n` leaf labels (with any numbers of
vertices), $d_\mu(N_1, N_2) = |\mu(N_1) \,\triangle\, \mu(N_2)|$, the size of the multiset
symmetric difference: each vector counts with the absolute difference of its multiplicities in
the two μ-representations, which is `card (μ(N₁) - μ(N₂)) + card (μ(N₂) - μ(N₁))`.

Source: [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
tree-sibling phylogenetic networks* (§5)][cardona2008distance]. -/
noncomputable def muDistance {m₁ m₂ : ℕ} (N₁ : LeafLabelled m₁ n) (N₂ : LeafLabelled m₂ n) :
    ℕ :=
  Multiset.card (muRepresentation N₁ - muRepresentation N₂) +
    Multiset.card (muRepresentation N₂ - muRepresentation N₁)

end Domains.Biology.Phylogenetics.MuDistance
