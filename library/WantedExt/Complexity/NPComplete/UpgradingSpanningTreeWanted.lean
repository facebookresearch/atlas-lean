/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UPGRADING SPANNING TREE is NP-complete

Source:
S. O. Krumke, M. V. Marathe, H. Noltemeier, R. Ravi, S. S. Ravi, R. Sundaram and H.-C. Wirth,
"Improving minimum cost spanning trees by upgrading nodes", Journal of Algorithms 33 (1999),
92-111, doi:10.1006/jagm.1999.1021 (Definition 2; Section 5, the proof of Lemma 16, pp. 109-110:
reduction from MINIMUM DOMINATING SET);
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MINIMUM UPGRADING SPANNING TREE.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree

/-!
# UPGRADING SPANNING TREE is NP-complete

INSTANCE: a connected graph `G = (V, E)`, three edge weights `d₀(e) ≥ d₁(e) ≥ d₂(e) ≥ 0` for
each `e ∈ E`, an upgrade cost `c(v) ∈ ℕ` for each `v ∈ V`, a bound `D ∈ ℕ`, and a positive
integer `K`.
QUESTION: is there a set `W ⊆ V` with `c(W) = ∑_{v ∈ W} c(v) ≤ K` such that the weight of a
minimum spanning tree of `G` under the edge weights `d_W` is at most `D`, where
`d_W(u, v) = d_i(u, v)` for `i = |W ∩ {u, v}|`?

This is the decision version of the upgrading minimum spanning tree problem of Krumke, Marathe,
Noltemeier, Ravi, Ravi, Sundaram and Wirth (Definition 2: "upgrade a set W ⊆ V of nodes such
that MST(G, d_W) ≤ D and c(W) is minimized"; `d_i(e)` "represents the length or delay of the
edge e if exactly i of its endpoints are upgraded"), MINIMUM UPGRADING SPANNING TREE in the
Crescenzi-Kann compendium. The proof of their Lemma 16 reduces MINIMUM DOMINATING SET to it, so
the decision version is NP-hard; a certificate is `W` with a spanning tree.

The minimum spanning tree weight is at most `D` exactly when some spanning tree of `G` weighs at
most `D` under `d_W`, which is what is stated. The graph is given as a list of edges
`(u, v, d₀, d₁, d₂)`, at most one per unordered pair; a spanning tree is a sublist of it whose
graph (`Cslib.Complexity.Karp.edgeGraph`) is a tree on all `n` vertices
(`SimpleGraph.IsTree`). Upgrade costs are a list with one entry per vertex.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states membership in `Cslib.Complexity.NP`, one of the two halves of NP-completeness
described in `WantedExt/README.md`. The other half, a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) from a proved NP-complete language, is a planned page until
the problem that the cited hardness proof reduces from is proved NP-complete here;
`Cslib.Complexity.NPHard.of_polyManyOneRed` and `Cslib.Complexity.NPComplete.mk` then combine the
two.
-/

/-- **UPGRADING SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted upgradingSpanningTree_mem_NP :
    upgradingSpanningTreeDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree
