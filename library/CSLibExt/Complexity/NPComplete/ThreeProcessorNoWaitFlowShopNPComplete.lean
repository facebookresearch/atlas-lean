/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop

/-- **THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242.

Source: H. Röck, "The three-machine no-wait flow shop is NP-complete", Journal of the ACM 31
(1984), 336-345, doi:10.1145/62.65. -/
public theorem threeProcessorNoWaitFlowShop_npComplete :
    Cslib.Complexity.NPComplete threeProcessorNoWaitFlowShopDec :=
  Cslib.Complexity.NPComplete.mk threeProcessorNoWaitFlowShop_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeProcessorNoWaitFlowShop)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
