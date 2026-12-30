/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion.Membership
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletionSatDecPolyManyOneRedMultipurposeParallelTwoMachinesWeightedCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: weighted completion time on two multi-purpose parallel machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

/-- Bounding total weighted completion time on two multi-purpose parallel machines is NP-complete.
-/
public theorem multipurposeParallelTwoMachinesWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete multipurposeParallelTwoMachinesWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk multipurposeParallelTwoMachinesWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelTwoMachinesWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
