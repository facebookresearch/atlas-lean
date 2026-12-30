/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree
import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM MINIMUM METRIC K-SPANNING TREE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree

/-- **MAXIMUM MINIMUM METRIC K-SPANNING TREE is NP-complete.** The decision problem MAXIMUM MINIMUM
METRIC K-SPANNING TREE belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: Crescenzi and Kann, MAXIMUM MINIMUM METRIC K-SPANNING TREE; Halldórsson, Iwano, Katoh, and
Tokuyama (1999). -/
public theorem maximumMinimumMetricKSpanningTree_npComplete :
    Cslib.Complexity.NPComplete maximumMinimumMetricKSpanningTreeDec :=
  Cslib.Complexity.NPComplete.mk maximumMinimumMetricKSpanningTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumMinimumMetricKSpanningTree)

end MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree
