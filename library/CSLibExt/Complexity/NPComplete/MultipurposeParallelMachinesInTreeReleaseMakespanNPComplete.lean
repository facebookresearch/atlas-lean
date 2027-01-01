/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanHardness
import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanMultipurposeParallelMachinesInTreeReleaseMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: unit jobs with in-tree precedence and release dates on multi-purpose machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

/-- The makespan decision problem for unit jobs with in-tree precedence and release dates on
multi-purpose parallel machines is NP-complete. -/
public theorem multipurposeParallelMachinesInTreeReleaseMakespan_npComplete :
    Cslib.Complexity.NPComplete multipurposeParallelMachinesInTreeReleaseMakespanDec :=
  Cslib.Complexity.NPComplete.mk multipurposeParallelMachinesInTreeReleaseMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelMachinesInTreeReleaseMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan
