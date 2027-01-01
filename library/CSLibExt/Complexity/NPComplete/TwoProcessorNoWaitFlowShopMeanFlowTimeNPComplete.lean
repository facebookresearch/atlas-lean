/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime

/-- **TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242
(comment: with a bound `K` on the sum of the completion times in place of the deadline, the
problem is NP-complete in the strong sense for `m` arbitrary, and open for fixed `m ≥ 2`).

Source: H. Röck, "Some new results in flow shop scheduling", Zeitschrift für Operations
Research 28 (1984), 1-16, doi:10.1007/BF01919082 (`F2|no-wait|∑ Cⱼ` is NP-hard in the strong
sense). -/
public theorem twoProcessorNoWaitFlowShopMeanFlowTime_npComplete :
    Cslib.Complexity.NPComplete twoProcessorNoWaitFlowShopMeanFlowTimeDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorNoWaitFlowShopMeanFlowTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorNoWaitFlowShopMeanFlowTime)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime
