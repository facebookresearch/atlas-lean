/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SemiDirectedNetworks

/-!
# Explicit characterization of semi-directed phylogenetic networks

Holtgrefe, Huber, van Iersel, Jones and Moulton characterize the mixed graphs that are
semi-directed networks, the semi-deorientations of rooted phylogenetic networks, by three
conditions: a condition on degrees, a sink on every cycle, and a $\wedge$-path between every two
vertices. They also compute the reticulation number of the semi-deorientation of a network with
$k$ roots from its numbers of edges, arcs and vertices. The definitions are in
`Domains.Biology.Phylogenetics.SemiDirectedNetworks`.

## References

* [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
  semi-directed phylogenetic networks and their multi-rootable variants* (Corollary 1 and
  Theorem 3)][holtgrefe2025characterizing] (not read; unverified).
-/

@[expose] public section

universe u

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)
open Domains.Biology.Phylogenetics.SemiDirectedNetworks

namespace WantedExt.Biology.Phylogenetics.SemiDirectedNetworksWanted

/-- **Explicit characterization of semi-directed phylogenetic networks.** Let $G = (V, E, A)$ be a
mixed graph on a finite nonempty vertex set $V$, and write $d(v)$ for the degree and $d^-(v)$ for
the in-degree of a vertex $v$. Then $G$ is a semi-directed network, the semi-deorientation of some
rooted phylogenetic network, if and only if

1. every vertex $v$ has $d(v) \ne 2$ and $d^-(v) \in \{0, d(v) - 1\}$;
2. every cycle of $G$, a closed path through at least three distinct vertices, has a sink: a
   vertex of the cycle into which the arcs from both of its neighbours on the cycle point; and
3. any two vertices $u$ and $v$ of $G$ are joined by a $\wedge$-path: a path from $u$ to $v$ made
   of two semi-directed paths (following edges in either direction and arcs forwards) that leave a
   common vertex.

Moreover, if $G$ is the semi-deorientation of a network with $k \ge 1$ roots, on any finite vertex
type, then its reticulation number $|A| - |R|$, where $R$ is the set of reticulations (the vertices
of in-degree at least $2$), equals $|E| + |A| - |V| + k$; in particular it equals
$|E| + |A| - |V| + 1$ for a semi-directed network.

Here a rooted phylogenetic network is a network with one root; its leaves carry no labels, and
their number is not bounded below.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (Corollary 1 and Theorem 3,
stated there for mixed graphs with a nonempty vertex set and for networks whose leaves are labelled
by a set of at least two taxa)][holtgrefe2025characterizing] (not read; unverified). -/
theorem_wanted isSemiDirected_iff_and_reticulationNumber_eq {V : Type u} [Finite V] [Nonempty V]
    (G : MixedGraph V) :
    (G.IsSemiDirected ↔
      (∀ v, G.degree v ≠ 2 ∧ (inDegree G.arcs v = 0 ∨ inDegree G.arcs v = G.degree v - 1)) ∧
      (∀ c, G.IsCycle c → G.HasSink c) ∧
      ∀ u v, ∃ p, G.IsWedgePath u v p) ∧
    (∀ (W : Type u) [Finite W] (D : Digraph W) (k : ℕ), 1 ≤ k → IsNetwork D k →
      G.IsSemiDeorientation D →
      (G.reticulationNumber : ℤ) =
        G.edges.edgeSet.ncard + {p : V × V | G.arcs.Adj p.1 p.2}.ncard - Nat.card V + k) ∧
    (G.IsSemiDirected →
      (G.reticulationNumber : ℤ) =
        G.edges.edgeSet.ncard + {p : V × V | G.arcs.Adj p.1 p.2}.ncard - Nat.card V + 1)

end WantedExt.Biology.Phylogenetics.SemiDirectedNetworksWanted
