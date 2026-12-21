/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduces to DOMINATING SET on bipartite graphs

Source:
A. A. Bertossi, "Dominating sets for split and bipartite graphs", Information Processing
Letters 19(1) (1984), 37-40, doi:10.1016/0020-0190(84)90126-1;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite

open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-!
# SAT reduces to DOMINATING SET on bipartite graphs

INSTANCE: a bipartite graph `G = (V, E)` and a positive integer `K`.
QUESTION: is there a dominating set `V' ⊆ V` with `|V'| ≤ K`, that is, every vertex not in `V'`
has a neighbor in `V'`?

The instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.DominatingSetDefs` ([GT2]: a simple graph on `Fin n` given by
an edge list, and the bound `K`). The restriction adds that the graph is bipartite, as Mathlib's
`SimpleGraph.IsBipartite` (`Colorable 2`: the vertices split into two sets with every edge
between them). As in the source, `K` is positive.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership in NP is proved in `CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMemNP`.
-/

/-- **SAT reduces to DOMINATING SET on bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi (1984). -/
public theorem_wanted satDec_polyManyOneRed_dominatingSetBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetBipartiteDec

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
