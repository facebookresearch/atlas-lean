/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH PARTITIONING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND14] GRAPH
PARTITIONING;
L. Hyafil and R. L. Rivest, "Graph partitioning and constructing optimal
decision trees are polynomial complete problems", Rapport de Recherche 33,
IRIA-Laboria, Rocquencourt (1973).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphPartitioningDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphPartitioning

/-!
# GRAPH PARTITIONING is NP-complete

INSTANCE: a graph `G = (V, E)`, weights `w(v) ∈ Z⁺` for each `v ∈ V` and `l(e) ∈ Z⁺` for each
`e ∈ E`, and positive integers `K` and `J`. QUESTION: is there a partition of `V` into disjoint
sets `V₁, V₂, ..., Vₘ` such that `∑_{v ∈ Vᵢ} w(v) ≤ K` for `1 ≤ i ≤ m` and such that if
`E' ⊆ E` is the set of edges that have their two endpoints in two different sets `Vᵢ`, then
`∑_{e ∈ E'} l(e) ≤ J`?

Vertices are `0, ..., n - 1`. A partition is given by a block label `c v` for every vertex; the
blocks are the nonempty fibres of `c` (the number `m` of blocks is free, and empty fibres add
nothing to a weight sum). Under `WellFormed` the edge list has one entry per edge, so each edge
of `E'` is counted once. Weights and lengths use the canonical binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GRAPH PARTITIONING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted graphPartitioning_mem_NP :
    graphPartitioningDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH PARTITIONING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hyafil and Rivest (1973), Theorem on p. 3 and its proof, pp.
3-5, a polynomial-time transformation from satisfiability with exactly three literals per clause to
the unit-weight case (blocks of at most $r$ vertices and at most $w$ cut edges, for given integers
$r$ and $w$), with the weighted version following a fortiori (p. 3). The reduction from SAT composes
this with the reduction to three literals per clause that Hyafil and Rivest attribute to Karp (p.
4); this composition is derived. -/
public theorem_wanted satDec_polyManyOneRed_graphPartitioning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphPartitioningDec

end MetaMathlibExt.Complexity.NPComplete.GraphPartitioning
