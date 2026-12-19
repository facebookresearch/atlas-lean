/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BOUNDED COMPONENT SPANNING FOREST with unit weights and fixed `B ≥ 3` is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND10] BOUNDED COMPONENT SPANNING FOREST,
p. 208, comment: "Remains NP-complete even if all weights equal 1 and B is any fixed integer
larger than 2 [Garey and Johnson, ——]" (unpublished);
M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected
subgraphs", Discrete Applied Mathematics 10 (1985), 139-153, doi:10.1016/0166-218X(85)90008-3,
Theorem 2.1(a).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB

open MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest
  (BoundedComponentSpanningForestInstance BoundedComponentSpanningForestFeasible)

/-!
# BOUNDED COMPONENT SPANNING FOREST with unit weights and fixed `B ≥ 3` is NP-complete

For a fixed integer `B ≥ 3`: INSTANCE: a graph `G = (V, E)`, a weight `w(v) = 1` for each
`v ∈ V`, and a positive integer `K ≤ |V|`. QUESTION: can the vertices in `V` be partitioned
into `k ≤ K` disjoint sets `V₁, V₂, …, V_k` such that, for `1 ≤ i ≤ k`, the subgraph of `G`
induced by `Vᵢ` is connected and the sum of the weights of the vertices in `Vᵢ` (its number of
vertices) does not exceed `B`?

This is BOUNDED COMPONENT SPANNING FOREST (`BoundedComponentSpanningForestWanted`, [ND10]) with
`B` no longer part of the instance. The instance is the graph, the weights and `K`, and
`withBound i B` appends the fixed `B` to obtain an instance of that problem, whose `WellFormed`
(simple edge list, one weight per vertex, `0 < K ≤ |V|`, `0 < B`) and question are reused
unchanged; `WellFormed` here adds that every weight equals `1`. The problem is polynomial for
unit weights and `B = 2` (Hadlock, by matching), so `3` is where hardness starts.

Hardness: Dyer and Frieze, Theorem 2.1(a), prove that deciding whether the vertices of a planar
bipartite graph can be partitioned into sets of exactly `k` vertices, each inducing a connected
subgraph, is NP-complete for every fixed `k ≥ 3`. With unit weights, `B = k` and `K = |V| / k`
(when `k` divides `|V|`), a partition into at most `K` connected sets of at most `B` vertices
must consist of exactly `K` sets of exactly `k` vertices, so their problem reduces to this one.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BOUNDED COMPONENT SPANNING FOREST with unit weights belongs to NP for every fixed `B ≥ 3`.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted boundedComponentSpanningForestUnitWeightsFixedB_mem_NP (B : ℕ) (hB : 3 ≤ B) :
    boundedComponentSpanningForestUnitWeightsDec B ∈ Cslib.Complexity.NP

/-- **SAT reduces to BOUNDED COMPONENT SPANNING FOREST with unit weights for every fixed `B ≥
3`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Dyer and Frieze (1985), Theorem 2.1(a), which proves
partitioning the vertices of a planar bipartite graph into connected sets of exactly $B$ vertices
NP-complete for every fixed $B \ge 3$; with unit weights and $K = |V|/B$ components, for a graph
with vertex set $V$, this is the problem here (derived). -/
public theorem_wanted satDec_polyManyOneRed_boundedComponentSpanningForestUnitWeightsFixedB
    (B : ℕ) (hB : 3 ≤ B) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (boundedComponentSpanningForestUnitWeightsDec B)

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB
