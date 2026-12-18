/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DEGREE-BOUNDED CONNECTED SUBGRAPH is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT26]
DEGREE-BOUNDED CONNECTED SUBGRAPH;
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 9);
M. Yannakakis, "Edge-deletion problems", SIAM Journal on Computing 10 (1981),
297-309, doi:10.1137/0210021.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphDefs
public import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH is NP-complete

INSTANCE: a graph `G = (V, E)`, a non-negative integer `d ≤ |V|`, and a positive integer
`K ≤ |E|`. QUESTION: is there a subset `E' ⊆ E` with `|E'| ≥ K` such that the subgraph
`G' = (V, E')` is connected and has no vertex with degree exceeding `d`?

`E'` is a sublist of the edge list; under `WellFormed` the edge list has no duplicate edges in
either orientation, so the sublist's length is `|E'|` and the edge list's length is `|E|`.
`G' = (V, E')` is the spanning subgraph `edgeGraph n E'` on all `n` vertices; connectivity is
Mathlib's `SimpleGraph.Connected` and degrees are Mathlib's `SimpleGraph.degree`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `degreeBoundedConnectedSubgraph_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphMemNP`.
-/

/-- **SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT26]; Yannakakis (1978),
Theorem 9; Yannakakis (1981). -/
public theorem_wanted satDec_polyManyOneRed_degreeBoundedConnectedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec degreeBoundedConnectedSubgraphDec

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph
