/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INDUCED PATH for bipartite graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT23] INDUCED PATH, comment ("Remains
NP-complete if G is bipartite"), attributed to M. Yannakakis, "Node- and edge-deletion
NP-complete problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing
(STOC 1978), 253-264, doi:10.1145/800133.804355.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.InducedPathBipartiteMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

open MetaMathlibExt.Complexity.NPComplete.InducedPath (InducedPathInstance InducedPathFeasible)

/-!
# INDUCED PATH for bipartite graphs is NP-complete

INSTANCE: a bipartite graph `G = (V, E)` and a positive integer `K ≤ |V|`.
QUESTION: is there a subset `V' ⊆ V` with `|V'| ≥ K` such that the subgraph induced by `V'` is a
simple path on `|V'|` vertices?

This is INDUCED PATH (Garey and Johnson [GT23], `InducedPathWanted`) restricted to bipartite
graphs; the comment to [GT23] reads "Remains NP-complete if G is bipartite", with the reference
[Yannakakis, 1978c]. The instance type, the graph, the parent's well-formedness (a simple edge
list and `0 < K ≤ |V|`) and the question are those of `InducedPathDefs`; the restriction adds
that the graph is bipartite (Mathlib's `SimpleGraph.IsBipartite`, that is, `Colorable 2`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`inducedPathBipartite_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.InducedPathBipartiteMemNP`.
The remaining half of NP-completeness is a polynomial-time many-one reduction from SAT.
-/

/-- **SAT reduces to INDUCED PATH for bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT23]; Yannakakis (1978). -/
public theorem_wanted satDec_polyManyOneRed_inducedPathBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec inducedPathBipartiteDec

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite
