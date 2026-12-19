/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM LEAF SPANNING TREE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MAXIMUM LEAF SPANNING
TREE.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeDefs
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree

/-!
# MAXIMUM LEAF SPANNING TREE is NP-complete

An undirected graph and a bound `K`. The question is whether the graph has a spanning tree with
at least `K` leaves. A connected edge set with `n - 1` edges is a tree, so acyclicity need not
be stated separately; the leaf count is witnessed by a list of at least `K` vertices each
incident with exactly one tree edge.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `maximumLeafSpanningTree_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP`.
-/

/-- **SAT reduces to MAXIMUM LEAF SPANNING TREE.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM LEAF SPANNING TREE. -/
public theorem_wanted satDec_polyManyOneRed_maximumLeafSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumLeafSpanningTreeDec

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
