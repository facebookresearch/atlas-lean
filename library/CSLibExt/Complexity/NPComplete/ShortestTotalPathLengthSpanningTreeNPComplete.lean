/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeHardness
import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SHORTEST TOTAL PATH LENGTH SPANNING TREE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree

/-- **SHORTEST TOTAL PATH LENGTH SPANNING TREE is NP-complete.** The decision problem, with the
bound `B` on the total path length included in the input, belongs to NP, and every decision problem
in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem shortestTotalPathLengthSpanningTree_npComplete :
    Cslib.Complexity.NPComplete shortestTotalPathLengthSpanningTreeDec :=
  Cslib.Complexity.NPComplete.mk shortestTotalPathLengthSpanningTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_shortestTotalPathLengthSpanningTree)

end MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
