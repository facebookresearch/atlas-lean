/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionMultipurposeParallelMachinesWeightedCompletionMemNP
import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionSatDecPolyManyOneRedMultipurposeParallelMachinesWeightedCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: weighted completion time on multi-purpose parallel machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion

/-- Bounding total weighted completion time on multi-purpose parallel machines is NP-complete. -/
public theorem multipurposeParallelMachinesWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete multipurposeParallelMachinesWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk multipurposeParallelMachinesWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelMachinesWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion
