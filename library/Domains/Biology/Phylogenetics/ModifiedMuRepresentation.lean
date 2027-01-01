/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.OrchardNetworks
public import MathlibExt.Combinatorics.Digraph.PathsBetween

/-!
# Modified μ-representation of phylogenetic networks

For a node `v` of a phylogenetic network, the μ-vector counts, for each taxon `a`, the directed
paths from `v` to the leaf labelled `a`. The modified μ-vector prepends the in-degree of `v`, and
the modified μ-representation is the multiset of the modified μ-vectors of all nodes. The size
of the multiset symmetric difference of two such representations is the μ*-distance.

The networks are those of `Domains.Biology.Phylogenetics.OrchardNetworks`: they are planted, with
a root of indegree 0 and outdegree 1. The network of the source is the part below the planted
root: its nodes are all vertices except the planted root, and its root is the single child of the
planted root. Every notion here is read on that network: the modified μ-representation runs over
the vertices other than the planted root, the in-degree does not count the arc from the planted
root, isomorphisms are bijections between the vertex sets without the planted roots, and
semi-binarity exempts the child of the planted root.

The μ-representation is due to Cardona, Rosselló and Valiente; the in-degree coordinate and the
μ*-distance to Reichling, van Iersel and Murakami.

## References

* G. Cardona, F. Rosselló and G. Valiente, *Comparison of tree-child phylogenetic networks*,
  IEEE/ACM Transactions on Computational Biology and Bioinformatics 6 (2009) 552–569,
  https://doi.org/10.1109/TCBB.2007.70270.
* C. Reichling, L. van Iersel and Y. Murakami, *Metrics for classes of semi-binary phylogenetic
  networks using μ-representations*, Advances in Applied Mathematics 172 (2026), 102953
  (Definition 1, Section 3.3), https://doi.org/10.1016/j.aam.2025.102953.
-/

@[expose] public section

namespace Phylogenetics.ModifiedMuRepresentation

open WantedExt.Biology.OrchardNetworksWanted

/-- The nodes of the network below the planted root: all vertices of `N` except `N.root`. -/
noncomputable def nodesBelowRoot {V X : Type*} (N : NetworkData V X) : Finset V := by
  classical
  exact N.vertices.erase N.root

/-- The in-degree of `v` in the network below the planted root: the number of arcs `u → v` of
`N` with `u ≠ N.root`. In a network (`IsNetwork`), it equals `indegree N v` except at the child
of the planted root, the root of the network below it, where it is `0`. -/
noncomputable def unplantedIndegree {V X : Type*} [Fintype V] (N : NetworkData V X)
    (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => u ≠ N.root ∧ N.graph.Adj u v).card

/-- **μ-vector.** For a vertex `v` and a taxon `a`, the number of directed paths of `N` from `v`
to a vertex labelled `a` (in a network, the leaf labelled `a`). Taxa that label no vertex get
`0`.

Source: G. Cardona, F. Rosselló and G. Valiente, *Comparison of tree-child phylogenetic
networks*, IEEE/ACM Transactions on Computational Biology and Bioinformatics 6 (2009) 552–569,
https://doi.org/10.1109/TCBB.2007.70270. -/
noncomputable def muVector {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V)
    (a : X) : ℕ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w => N.label w = some a), (N.graph.pathsBetween v w).card

/-- **Modified μ-vector.** The pair of the in-degree of `v` in the network below the planted
root (`unplantedIndegree`) and the μ-vector of `v`.

Source: C. Reichling, L. van Iersel and Y. Murakami, *Metrics for classes of semi-binary
phylogenetic networks using μ-representations*, Advances in Applied Mathematics 172 (2026),
102953 (Definition 1), https://doi.org/10.1016/j.aam.2025.102953. -/
noncomputable def muStarVector {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V) :
    ℕ × (X → ℕ) :=
  (unplantedIndegree N v, muVector N v)

/-- **Modified μ-representation.** The multiset of the modified μ-vectors of the nodes of the
network below the planted root, one entry per node.

Source: C. Reichling, L. van Iersel and Y. Murakami, *Metrics for classes of semi-binary
phylogenetic networks using μ-representations*, Advances in Applied Mathematics 172 (2026),
102953 (Definition 1), https://doi.org/10.1016/j.aam.2025.102953. -/
noncomputable def muStarRepresentation {V X : Type*} [Fintype V] (N : NetworkData V X) :
    Multiset (ℕ × (X → ℕ)) :=
  (nodesBelowRoot N).val.map (muStarVector N)

/-- **μ*-distance.** The cardinality of the multiset symmetric difference of the modified
μ-representations of `N` and `M`: each modified μ-vector counts with the absolute difference of
its multiplicities in the two representations.

Source: C. Reichling, L. van Iersel and Y. Murakami, *Metrics for classes of semi-binary
phylogenetic networks using μ-representations*, Advances in Applied Mathematics 172 (2026),
102953 (Section 3.3), https://doi.org/10.1016/j.aam.2025.102953. -/
noncomputable def muStarDistance {V W X : Type*} [Fintype V] [Fintype W]
    (N : NetworkData V X) (M : NetworkData W X) : ℕ := by
  classical
  exact Multiset.card (muStarRepresentation N - muStarRepresentation M +
    (muStarRepresentation M - muStarRepresentation N))

/-- **Isomorphic networks.** The networks below the planted roots of `N` and `M` are isomorphic:
some map `f` is a bijection from the vertices of `N` other than `N.root` onto the vertices of `M`
other than `M.root`, carries arcs between such vertices to arcs and non-arcs to non-arcs, and
keeps every label. -/
def Isomorphic {V W X : Type*} (N : NetworkData V X) (M : NetworkData W X) : Prop :=
  ∃ f : V → W, Set.BijOn f ↑(nodesBelowRoot N) ↑(nodesBelowRoot M) ∧
    (∀ u ∈ nodesBelowRoot N, ∀ v ∈ nodesBelowRoot N, N.graph.Adj u v ↔ M.graph.Adj (f u) (f v)) ∧
    ∀ v ∈ nodesBelowRoot N, M.label (f v) = N.label v

/-- **Semi-binary.** Every tree node of `N` (indegree 1, outdegree at least 2) other than the
child of the planted root has degree 3. The child of the planted root, the root of the network
below it, is exempt; reticulations may have any indegree. This predicate says nothing else:
being a network is a separate hypothesis (`IsNetwork`). -/
def IsSemiBinary {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  ∀ v, IsTreeNode N v → ¬ N.graph.Adj N.root v → indegree N v + outdegree N v = 3

/-- **Stack-free.** No reticulation of `N` is a child of a reticulation. -/
def IsStackFree {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  ∀ u v, IsReticulation N u → IsReticulation N v → ¬ N.graph.Adj u v

end Phylogenetics.ModifiedMuRepresentation
