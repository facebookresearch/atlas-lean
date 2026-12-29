/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UnrootedTreeBasedProximity

/-!
# Four equal measures of proximity to tree-based unrooted networks

Fischer and Francis prove that the four measures `ℓ`, `p`, `t` and `τ` of
`Domains.Biology.Phylogenetics.UnrootedNetwork` agree on every proper unrooted phylogenetic network
with at least two leaves, and that each of them vanishes exactly on the tree-based networks
(Theorem 3.2, p. 6). The source's `τ` uses the tier of its Section 2 (p. 4), whose deletions also
suppress ends left with degree two; here the tier counts plain edge removals, as the source's
proof of Theorem 3.2 does (p. 8).

## References

* [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for unrooted
  phylogenetic networks* (Theorem 3.2)][fischer2020treebasedProximity]
-/

@[expose] public section

namespace WantedExt.Biology.UnrootedTreeBasedProximityWanted

open Domains.Biology.Phylogenetics.UnrootedNetwork

/-- **Four equal proximity measures.** Let $G$ be a proper unrooted phylogenetic network on a
finite vertex type, whose leaf set $X$ (its vertices with exactly one neighbour) has at least two
elements. Let $\ell$ be the least number of leaves of a spanning tree of $G$ that are not leaves of
$G$; let $p = k + 1 - |X|$, where $k$ is the least length of an ordered path partition of $G$ (a
list of nonempty paths in which every vertex lies exactly once and each path after the first has
an endpoint adjacent to a vertex of an earlier path); let $t$ be the least number of leaves whose
attachment to edges of $G$ makes it tree-based (gives it a spanning tree whose leaves are exactly
its leaves); and let $\tau$ be the least tier of a support network of $G$ (a connected subgraph on
all of its vertices whose leaves are exactly the leaves of $G$), where the tier of a graph is the
least number of its edges whose removal, without suppressing any vertex, leaves a spanning tree.
Then

$$\ell(G) = p(G) = t(G) = \tau(G),$$

and $G$ is tree-based exactly when $\ell$, $t$, $p$ and $\tau$ are all $0$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for unrooted
phylogenetic networks* (Theorem 3.2, p. 6)][fischer2020treebasedProximity] for the equalities among
$\ell$, $p$ and $t$ and for the characterization of tree-based networks, there with the tier of its
Section 2 (p. 4), whose deletions also suppress ends left with degree two. With the tier counted by
plain removals, as here and as in its Figure 2 (p. 4) and its proof of Theorem 3.2 (p. 8), the
equality $\ell = \tau$ and the equivalence of tree-basedness with $\tau = 0$ are derived here. -/
theorem_wanted proximityMeasures_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsNetwork G) (hP : IsProper G) (hX : 2 ≤ (leaves G).ncard) :
    (spanningTreeLeafExcess G = pathPartitionExcess G ∧
        pathPartitionExcess G = leafAdditionDistance G ∧
        leafAdditionDistance G = minSupportTier G) ∧
      (IsTreeBased G ↔ spanningTreeLeafExcess G = 0 ∧ leafAdditionDistance G = 0 ∧
        pathPartitionExcess G = 0 ∧ minSupportTier G = 0)

end WantedExt.Biology.UnrootedTreeBasedProximityWanted
