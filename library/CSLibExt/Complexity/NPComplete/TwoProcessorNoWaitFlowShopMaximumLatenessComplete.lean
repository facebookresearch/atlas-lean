/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessMemNP
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessSatDecPolyManyOneRedTwoProcessorNoWaitFlowShopMaximumLateness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness

/-- **TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS is NP-complete.** The decision problem
over bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: H. Röck, "Some new results in flow shop scheduling", Zeitschrift für Operations Research
28 (1984), 1-16, doi:10.1007/BF01919082 (`F2|no-wait|Lmax` is NP-hard in the strong sense).

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität
Osnabrück, table "Flow-shop problems with no-wait" (`F2|no-wait|Lmax`, minimal NP-hard, credited
to Röck 1984).

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242 (the
deadline version, solvable in polynomial time for `m = 2`, Gilmore and Gomory 1964). -/
public theorem twoProcessorNoWaitFlowShopMaximumLateness_npComplete :
    Cslib.Complexity.NPComplete twoProcessorNoWaitFlowShopMaximumLatenessDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorNoWaitFlowShopMaximumLateness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorNoWaitFlowShopMaximumLateness)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness
