/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling
import CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR SCHEDULING WITH CHAIN PRECEDENCE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling

/-- **TWO-PROCESSOR SCHEDULING WITH CHAIN PRECEDENCE is NP-complete.** The decision problem belongs
to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem twoProcessorChainPrecedenceScheduling_npComplete :
    Cslib.Complexity.NPComplete twoProcessorChainPrecedenceSchedulingDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorChainPrecedenceScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorChainPrecedenceScheduling)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling
