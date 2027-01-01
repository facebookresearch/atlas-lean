/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphHardness
import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphMemNP

/-!
# CONNECTED TRANSITIVE SUBGRAPH is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

/-- **CONNECTED TRANSITIVE SUBGRAPH is NP-complete.** The decision problem on bitstrings belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT29] TRANSITIVE SUBGRAPH, comment. M.
Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM
Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355 (Theorem 15 and
the closing remark of Section 4). -/
public theorem connectedTransitiveSubgraph_npComplete :
    Cslib.Complexity.NPComplete connectedTransitiveSubgraphDec :=
  Cslib.Complexity.NPComplete.mk connectedTransitiveSubgraph_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_connectedTransitiveSubgraph)

end MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph
