/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsSatDecPolyManyOneRedMptFlowShopTwoMachinesUnitChainsLateJobs
import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsMptFlowShopTwoMachinesUnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `FMPT2|chains;p_ij=1|ΣU_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs

/-- The two-machine unit-time multiprocessor-task flow shop with chain precedence and a bound on
the number of late jobs is NP-complete. -/
public theorem mptFlowShopTwoMachinesUnitChainsLateJobs_npComplete :
    Cslib.Complexity.NPComplete mptFlowShopTwoMachinesUnitChainsLateJobsDec :=
  Cslib.Complexity.NPComplete.mk mptFlowShopTwoMachinesUnitChainsLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mptFlowShopTwoMachinesUnitChainsLateJobs)

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs
