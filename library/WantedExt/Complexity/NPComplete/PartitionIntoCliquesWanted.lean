/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITION INTO CLIQUES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO
CLIQUES;
R. M. Karp, "Reducibility among combinatorial problems", in R. E. Miller and
J. W. Thatcher (eds.), *Complexity of Computer Computations*, Plenum Press
(1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (as CLIQUE COVER).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques

/-!
# PARTITION INTO CLIQUES is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: can the vertices of
`G` be partitioned into `k ≤ K` disjoint sets `V₁, ..., Vₖ` such that, for `1 ≤ i ≤ k`, the
subgraph induced by `Vᵢ` is a complete graph?

The partition is given by the map `c : V → Fin k` sending each vertex to the index of its
block, so `Vⱼ = c⁻¹(j)`; "induces a complete graph" is Mathlib's `IsClique`. An empty block is
allowed; dropping it gives a partition with fewer blocks, so this does not change the answer.
Equivalently, the complement of `G` is `K`-colorable; the statement uses cliques directly, as
the source does.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `partitionIntoCliques_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMemNP`.
-/

/-- **SAT reduces to PARTITION INTO CLIQUES.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT15]; Karp (1972). -/
public theorem_wanted satDec_polyManyOneRed_partitionIntoCliques :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesDec

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
