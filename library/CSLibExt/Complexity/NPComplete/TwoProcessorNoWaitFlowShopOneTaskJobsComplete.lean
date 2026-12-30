/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR NO-WAIT FLOW SHOP WITH ONE-TASK JOBS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

/-- **TWO-PROCESSOR NO-WAIT FLOW SHOP WITH ONE-TASK JOBS is NP-complete.** The decision problem
over bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, comment on
p. 242.

Source: S. Sahni and Y. Cho, "Complexity of scheduling shops with no wait in process",
Mathematics of Operations Research 4 (1979), 448-457, doi:10.1287/moor.4.4.448. -/
public theorem twoProcessorNoWaitFlowShopOneTaskJobs_npComplete :
    Cslib.Complexity.NPComplete twoProcessorNoWaitFlowShopOneTaskJobsDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorNoWaitFlowShopOneTaskJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorNoWaitFlowShopOneTaskJobs)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
