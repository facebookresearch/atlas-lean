/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanSatDecPolyManyOneRedMultipurposeParallelMachinesMakespan
import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `PMPM||C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan

/-- Scheduling on multipurpose parallel machines with a makespan bound is NP-complete. -/
public theorem multipurposeParallelMachinesMakespan_npComplete :
    Cslib.Complexity.NPComplete multipurposeParallelMachinesMakespanDec :=
  Cslib.Complexity.NPComplete.mk multipurposeParallelMachinesMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelMachinesMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan
