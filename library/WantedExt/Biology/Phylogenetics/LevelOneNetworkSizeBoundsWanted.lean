/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LevelOneNetworkSizeBounds

/-!
# Softwired clusters and triplets of binary level-1 networks

Gambette, Huber and Kelk count the softwired clusters of a binary level-1 network $N$ with $n$
leaves, leaf set $X$ and $c_N$ non-trivial cut arcs: $\mathcal S(N) \setminus \{X\}$ has
$3n - 4 - c_N$ elements (Theorem 4.1). They also show that the number of triplets consistent with
$N$ is not determined in the same way by the numbers of leaves, galls and non-trivial cut arcs
(Proposition 4.2). The networks, the softwired cluster system and the consistent triplets are
defined in `Domains.Biology.Phylogenetics.LevelOneNetworkSizeBounds`, which also proves the vertex,
arc and gall bounds of Section 3 of the source (Lemma 3.1 and Theorem 3.2).

## References

* [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic
  networks from triplets and clusters*][gambette2017level1].
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.LevelOneNetworkSizeBoundsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.LevelOneNetworkSizeBounds
open Digraph.SecondNeighborhood (outDegree)

/-- **Softwired clusters of binary level-1 networks.** Let $n \ge 2$ and let $N$ be a binary
level-1 network with $n$ leaves, leaf set $X$ and $c_N$ non-trivial cut arcs: a binary phylogenetic
network (acyclic, every vertex reachable from the root, the root of in-degree $0$ and out-degree
$2$, every other vertex of in- and out-degrees $(1, 0)$, $(1, 2)$ or $(2, 1)$) in which every
biconnected component of the underlying undirected graph (a maximal subgraph that is connected and
stays connected after deleting any one of its vertices) contains at most one reticulation (vertex
of in-degree two) and every cycle of the underlying undirected graph has at least four vertices;
$c_N$ counts the arcs whose deletion disconnects the underlying undirected graph and whose head has
an outgoing arc. Let $\mathcal S(N)$ be the softwired cluster system of $N$: the sets of the leaves
reachable from a vertex $w \in W$ by a directed path in $T$ (paths of length zero included), where
$T$, with a set $W$ of vertices, is a subgraph of $N$ subdividing a phylogenetic tree on $X$: all
arcs of $T$ are arcs of $N$ between vertices of $W$, $W$ contains $X$, some $t \in W$ has no
incoming arc and at least two outgoing arcs in $T$ and reaches every vertex of $W$ in $T$, every
other vertex of $W$ has exactly one incoming arc in $T$, and every vertex of $W$ without outgoing
arc in $T$ lies in $X$. Then, in the integers,

$$|\mathcal S(N) \setminus \{X\}| = 3n - 4 - c_N.$$

Source: [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (Theorem 4.1)][gambette2017level1]. -/
theorem_wanted ncard_softwiredClusters_sdiff {V : Type*} [Finite V] {G : Digraph V} {r : V}
    {n : ℕ} (hn₂ : 2 ≤ n) (hN : IsLevelOneNetwork G r) (hn : leafCount G = n) :
    ((softwiredClusters G \ {{x | outDegree G x = 0}}).ncard : ℤ) =
      3 * n - 4 - nontrivialCutArcCount G

/-- **No triplet count from leaves, galls and cut arcs.** For every $n \ge 6$ there are binary
level-1 networks $N_1$ and $N_2$, each with $n$ leaves, that agree in their gall counts and in their
counts of non-trivial cut arcs but differ in their numbers of consistent triplets,
$|\mathcal R(N_1)| \ne |\mathcal R(N_2)|$. Here a binary level-1 network is a binary phylogenetic
network (acyclic, every vertex reachable from the root, the root of in-degree $0$ and out-degree
$2$, every other vertex of in- and out-degrees $(1, 0)$, $(1, 2)$ or $(2, 1)$) in which every
biconnected component of the underlying undirected graph (a maximal subgraph that is connected and
stays connected after deleting any one of its vertices) contains at most one reticulation (vertex
of in-degree two) and every cycle of the underlying undirected graph has at least four vertices; a
gall is a biconnected component with more than one edge; a non-trivial cut arc is an arc whose
deletion disconnects the underlying undirected graph and whose head has an outgoing arc; and a
triplet $ab|c$ on distinct leaves $a$, $b$, $c$, the same triplet as $ba|c$, is consistent with
$N$ when there are distinct vertices $v$ and $w$ and directed paths from $v$ to $c$, from $v$ to
$w$, from $w$ to $a$ and from $w$ to $b$, no vertex being interior to two of them. The vertex sets
of $N_1$ and $N_2$ are $\{0, \dots, m_1 - 1\}$ and $\{0, \dots, m_2 - 1\}$ for some natural
numbers $m_1$ and $m_2$.

Source: [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (Proposition 4.2)][gambette2017level1]. -/
theorem_wanted exists_tripletCount_ne {n : ℕ} (hn : 6 ≤ n) :
    ∃ (m₁ m₂ : ℕ) (G₁ : Digraph (Fin m₁)) (G₂ : Digraph (Fin m₂)) (r₁ : Fin m₁) (r₂ : Fin m₂),
      IsLevelOneNetwork G₁ r₁ ∧ IsLevelOneNetwork G₂ r₂ ∧ leafCount G₁ = n ∧
        leafCount G₂ = n ∧ gallCount G₁ = gallCount G₂ ∧
        nontrivialCutArcCount G₁ = nontrivialCutArcCount G₂ ∧ tripletCount G₁ ≠ tripletCount G₂

end WantedExt.Biology.Phylogenetics.LevelOneNetworkSizeBoundsWanted
