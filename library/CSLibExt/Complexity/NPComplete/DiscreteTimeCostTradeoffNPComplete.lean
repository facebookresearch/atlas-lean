/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffHardness
import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffMemNP

/-!
# DISCRETE TIME-COST TRADEOFF is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff

/-- **DISCRETE TIME-COST TRADEOFF is NP-complete.** The decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: P. De, E. J. Dunne, J. B. Ghosh, and C. E. Wells, "Complexity of the discrete time-cost
tradeoff problem for project networks", Operations Research 45 (1997), 302-306,
doi:10.1287/opre.45.2.302 (Section 2). -/
public theorem discreteTimeCostTradeoff_npComplete :
    Cslib.Complexity.NPComplete discreteTimeCostTradeoffDec :=
  Cslib.Complexity.NPComplete.mk discreteTimeCostTradeoff_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_discreteTimeCostTradeoff)

end MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff
