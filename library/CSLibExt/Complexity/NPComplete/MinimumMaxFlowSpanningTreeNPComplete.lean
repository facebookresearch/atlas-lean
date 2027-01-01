/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeHardness
import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM MAX-FLOW SPANNING TREE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree

/-- **MINIMUM MAX-FLOW SPANNING TREE is NP-complete.** The decision problem MINIMUM MAX-FLOW
SPANNING TREE belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Johnson (1985), NP-completeness column 14, problem [1]; Camerini, Galbiati and Maffioli
(1980). -/
public theorem minimumMaxFlowSpanningTree_npComplete :
    Cslib.Complexity.NPComplete minimumMaxFlowSpanningTreeDec :=
  Cslib.Complexity.NPComplete.mk minimumMaxFlowSpanningTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumMaxFlowSpanningTree)

end MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree
