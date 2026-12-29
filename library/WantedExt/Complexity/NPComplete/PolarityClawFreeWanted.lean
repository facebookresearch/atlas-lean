/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# POLARITY OF CLAW-FREE GRAPHS is NP-complete

Source:
R. Churchley and J. Huang, "On the polarity and monopolarity of graphs", Journal of Graph Theory
76 (2014), 138-148, doi:10.1002/jgt.21755 (recognizing polarity is NP-complete for claw-free
graphs).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.PolarityClawFree
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PolarityClawFree

/-!
# POLARITY OF CLAW-FREE GRAPHS is NP-complete

INSTANCE: a claw-free graph `G = (V, E)` (no induced subgraph isomorphic to the claw `K₁,₃`; ISGCI
class `gc_62`).
QUESTION: is `G` polar, i.e. can `V` be partitioned into `A` and `B` such that `G[A]` is a complete
multipartite graph (its complement is a disjoint union of cliques) and `G[B]` is a disjoint union of
cliques?

Churchley and Huang prove that recognizing polarity is NP-complete for claw-free graphs (while
monopolarity is polynomial there). Membership in NP: the partition is a polynomial certificate.

The instance type, the graph and the question are reused from `PolarityDefs`
(`PolarityTwoKTwoCFiveFree.PolarityTwoKTwoCFiveFreeInstance`, `PolarityTwoKTwoCFiveFree.Graph`,
`PolarityTwoKTwoCFiveFree.PolarityTwoKTwoCFiveFreeFeasible`, which says only that the graph is
polar in the sense of `PolarityTriangleFree.IsPolar`); this module replaces the `(2K₂, C₅)`-freeness
by claw-freeness, MathlibExt's `SimpleGraph.IsClawFree` (no vertex with three pairwise non-adjacent
distinct neighbors, equivalent to the claw not being an induced subgraph,
`SimpleGraph.isClawFree_iff_not_isIndContained`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`CSLibExt.Complexity.NPComplete.PolarityClawFree` proves membership in NP
(`polarityClawFree_mem_NP`). The remaining target is a polynomial-time many-one reduction from SAT.
-/

/-- **SAT reduces to POLARITY OF CLAW-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Churchley and Huang (2014). -/
public theorem_wanted satDec_polyManyOneRed_polarityClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec polarityClawFreeDec

end MetaMathlibExt.Complexity.NPComplete.PolarityClawFree
