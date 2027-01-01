/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsHardness
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsMultipurposeParallelTwoMachinesUnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: late jobs in unit-time chains on two multi-purpose machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs

/-- Bounding the number of late jobs for chains of unit jobs on two multi-purpose parallel machines
is NP-complete. -/
public theorem multipurposeParallelTwoMachinesUnitChainsLateJobs_npComplete :
    Cslib.Complexity.NPComplete multipurposeParallelTwoMachinesUnitChainsLateJobsDec :=
  Cslib.Complexity.NPComplete.mk multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsLateJobs)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs
