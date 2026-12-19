/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BOUNDED COMPONENT SPANNING FOREST is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND10] BOUNDED COMPONENT SPANNING
FOREST; F. O. Hadlock, "Minimum spanning forests of bounded trees", Proceedings of the 5th
Southeastern Conference on Combinatorics, Graph Theory and Computing, Utilitas Mathematica
(1974), 449-460; M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into
connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153,
doi:10.1016/0166-218X(85)90008-3.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest

/-!
# BOUNDED COMPONENT SPANNING FOREST is NP-complete

INSTANCE: a graph `G = (V, E)`, a weight `w(v) ∈ ℤ₀⁺` for each `v ∈ V`, and positive integers
`K ≤ |V|` and `B`. QUESTION: can the vertices in `V` be partitioned into `k ≤ K` disjoint sets
`V₁, ..., V_k` such that, for `1 ≤ i ≤ k`, the subgraph of `G` induced by `Vᵢ` is connected and
the sum of the weights of the vertices in `Vᵢ` does not exceed `B`?

The partition is a surjective block map `c : Fin n → Fin k` (parts are nonempty, as Mathlib's
`SimpleGraph.Connected` requires); each part induces a connected subgraph (`SimpleGraph.induce`)
and has weight at most `B`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BOUNDED COMPONENT SPANNING FOREST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted boundedComponentSpanningForest_mem_NP :
    boundedComponentSpanningForestDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BOUNDED COMPONENT SPANNING FOREST.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Dyer and Frieze (1985), Theorem 2.1(a), which proves
partitioning the vertices into connected sets of exactly $k$ vertices NP-complete for each fixed
$k \ge 3$; BOUNDED COMPONENT SPANNING FOREST with unit weights, component bound $B = k$ and
$K = |V|/k$ components, for a graph with vertex set $V$, is that problem (derived); Dyer and Frieze
(§1) cite Garey and Johnson (1979) and Hadlock (1974) for the general case. -/
public theorem_wanted satDec_polyManyOneRed_boundedComponentSpanningForest :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedComponentSpanningForestDec

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest
