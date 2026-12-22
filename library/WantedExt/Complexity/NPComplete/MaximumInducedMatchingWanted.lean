/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM INDUCED MATCHING is NP-complete

Source:
L. J. Stockmeyer and V. V. Vazirani, "NP-completeness of some generalizations of the maximum
matching problem", Information Processing Letters 15 (1982), 14-19; K. Cameron, "Induced
matchings", Discrete Applied Mathematics 24 (1989), 97-102 (NP-completeness for bipartite
graphs, polynomial for chordal graphs).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs
public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

/-!
# MAXIMUM INDUCED MATCHING is NP-complete

An undirected graph and a bound `K`. The question is whether the graph has an induced matching
of at least `K` edges: a set of pairwise disjoint edges with no edge of the graph joining two
different matched edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `maximumInducedMatching_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.MaximumInducedMatchingMemNP`.
-/

/-- **SAT reduces to MAXIMUM INDUCED MATCHING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: L. J. Stockmeyer and V. V. Vazirani, "NP-completeness of
some generalizations of the maximum matching problem", Information Processing Letters 15 (1982),
14-19; K. Cameron, "Induced matchings", Discrete Applied Mathematics 24 (1989), 97-102
(NP-completeness for bipartite graphs, polynomial for chordal graphs). -/
public theorem_wanted satDec_polyManyOneRed_maximumInducedMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumInducedMatchingDec

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching
