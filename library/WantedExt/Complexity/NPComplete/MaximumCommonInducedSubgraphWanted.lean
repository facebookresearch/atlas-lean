/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM COMMON INDUCED SUBGRAPH is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MAXIMUM COMMON INDUCED
SUBGRAPH.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphDefs
public import CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph

/-!
# MAXIMUM COMMON INDUCED SUBGRAPH is NP-complete

Two undirected graphs and a bound `K`. The question is whether they have a common induced
subgraph on at least `K` vertices: subsets of vertices of the two graphs and a bijection
between them preserving adjacency in both directions.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `maximumCommonInducedSubgraph_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphMemNP`.
-/

/-- **SAT reduces to MAXIMUM COMMON INDUCED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM COMMON INDUCED SUBGRAPH. -/
public theorem_wanted satDec_polyManyOneRed_maximumCommonInducedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumCommonInducedSubgraphDec

end MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph
