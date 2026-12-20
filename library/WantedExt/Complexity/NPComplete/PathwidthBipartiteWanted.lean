/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PATHWIDTH OF BIPARTITE GRAPHS is NP-complete

Source:
T. Kloks, H. Bodlaender, H. Müller and D. Kratsch, "Computing treewidth and minimum fill-in: all
you need are the minimal separators", Algorithms (ESA '93), Lecture Notes in Computer Science 726
(1993), 260-271, doi:10.1007/3-540-57273-2_61;
Wikipedia, "Pathwidth" (section "Computing path-decompositions"), which records this result.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite

/-!
# PATHWIDTH OF BIPARTITE GRAPHS is NP-complete

INSTANCE: a bipartite graph `G = (V, E)` and a positive integer `K`.
QUESTION: is the pathwidth of `G` at most `K`?

This is PATHWIDTH restricted to bipartite graphs (Mathlib's `SimpleGraph.IsBipartite`, a proper
2-coloring). Kloks, Bodlaender, Müller and Kratsch show that PATHWIDTH is NP-complete on
bipartite distance-hereditary graphs; bipartite graphs contain them, so PATHWIDTH stays
NP-complete on bipartite graphs (Wikipedia, "Pathwidth", records both statements with this
citation).

The instance, graph and question are shared with PATHWIDTH OF CHORDAL GRAPHS through
`CSLibExt.Complexity.NPComplete.PathwidthDefs`: vertex count, edge list on `Fin n` and bound
`K` (`PathwidthChordalGraphsInstance`, `PathwidthChordalGraphs.Graph`), and the question
`PathwidthChordalGraphs.PathwidthChordalGraphsFeasible`: some path decomposition (bags
`X 0, …, X (r - 1)` covering every vertex and every edge, each vertex in a contiguous run of
bags, `PathwidthChordalGraphs.IsPathDecomposition`) has every bag of size at most `K + 1`. That
question does not mention chordality. Well-formedness is the parent's simple-edge-list condition
and `0 < K` (as in the parent, the source's "positive integer k"), with the class restriction in
place of chordality.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in NP is proved in `CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP`.
The remaining statement asks for a polynomial-time many-one reduction from SAT.
-/

/-- **SAT reduces to PATHWIDTH OF BIPARTITE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kloks, Bodlaender, Müller and Kratsch (1993). -/
public theorem_wanted satDec_polyManyOneRed_pathwidthBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthBipartiteDec

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite
