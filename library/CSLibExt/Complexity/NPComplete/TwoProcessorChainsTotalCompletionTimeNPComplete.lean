/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR CHAINS SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime

/-- **TWO-PROCESSOR CHAINS SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME is NP-complete.** The
decision problem belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction. -/
public theorem twoProcessorChainsTotalCompletionTime_npComplete :
    Cslib.Complexity.NPComplete twoProcessorChainsTotalCompletionTimeDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorChainsTotalCompletionTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorChainsTotalCompletionTime)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime
