/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DOMATIC NUMBER is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT3] DOMATIC NUMBER
(transformation from 3SAT, credited there to unpublished work of Garey, Johnson,
and Tarjan);
H. Kaplan and R. Shamir, "The domatic number problem on some perfect graph
families", Information Processing Letters 49 (1994), 51-56,
doi:10.1016/0020-0190(94)90054-X (a published proof, already for split graphs
and for bipartite graphs).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DomaticNumberDefs
public import CSLibExt.Complexity.NPComplete.DomaticNumberMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumber

/-!
# DOMATIC NUMBER is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: is the domatic
number of `G` at least `K`, i.e. can `V` be partitioned into `k ≥ K` disjoint sets
`V₁, ..., Vₖ` such that each `Vᵢ` is a dominating set for `G` (every vertex lies in `Vᵢ` or is
adjacent to a vertex of `Vᵢ`)?

The partition is given by the map `c : V → Fin k` sending each vertex to the index of its
block, so `Vⱼ = c⁻¹(j)`; "dominating set" is `SimpleGraph.IsDominating`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from 3SAT
(`Cslib.Complexity.Karp.sat3Dec`). `domaticNumber_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.DomaticNumberMemNP`.
-/

/-- **3SAT reduces to DOMATIC NUMBER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT3]; Kaplan and Shamir (1994).
-/
public theorem_wanted sat3Dec_polyManyOneRed_domaticNumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec domaticNumberDec

end MetaMathlibExt.Complexity.NPComplete.DomaticNumber
