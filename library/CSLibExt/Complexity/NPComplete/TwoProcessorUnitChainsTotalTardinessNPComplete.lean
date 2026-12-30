/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR UNIT TASKS WITH CHAIN PRECEDENCE, TOTAL TARDINESS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness

/-- **TWO-PROCESSOR UNIT TASKS WITH CHAIN PRECEDENCE, TOTAL TARDINESS is NP-complete.** The decision
problem belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction. -/
public theorem twoProcessorUnitChainsTotalTardiness_npComplete :
    Cslib.Complexity.NPComplete twoProcessorUnitChainsTotalTardinessDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorUnitChainsTotalTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorUnitChainsTotalTardiness)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness
