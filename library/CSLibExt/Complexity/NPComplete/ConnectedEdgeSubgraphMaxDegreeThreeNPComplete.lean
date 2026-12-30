/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeMemNP
import CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeSatDecPolyManyOneRedConnectedEdgeSubgraphMaxDegreeThree

/-!
# CONNECTED EDGE-SUBGRAPH is NP-complete on graphs of maximum degree at most 3
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree

/-- **CONNECTED EDGE-SUBGRAPH is NP-complete on graphs of maximum degree at most 3.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT28] EDGE-SUBGRAPH, comment. M. Yannakakis,
"Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM Symposium on
Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355 (Theorem 12 and its Remark
(2)). -/
public theorem connectedEdgeSubgraphMaxDegreeThree_npComplete :
    Cslib.Complexity.NPComplete connectedEdgeSubgraphMaxDegreeThreeDec :=
  Cslib.Complexity.NPComplete.mk connectedEdgeSubgraphMaxDegreeThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_connectedEdgeSubgraphMaxDegreeThree)

end MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree
