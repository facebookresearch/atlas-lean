/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsHardness
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsMpmFlowShopTwoMachinesUnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `FMPM2|chains;p_ij=1|ΣU_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs

/-- The two-machine unit-time multipurpose flow shop with chain precedence and a bound on the
number of late jobs is NP-complete. -/
public theorem mpmFlowShopTwoMachinesUnitChainsLateJobs_npComplete :
    Cslib.Complexity.NPComplete mpmFlowShopTwoMachinesUnitChainsLateJobsDec :=
  Cslib.Complexity.NPComplete.mk mpmFlowShopTwoMachinesUnitChainsLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsLateJobs)

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs
