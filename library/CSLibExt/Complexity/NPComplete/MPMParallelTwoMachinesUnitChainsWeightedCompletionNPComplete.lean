/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Hardness
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: weighted completion time for unit-time chains on two multi-purpose machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion

/-- Bounding total weighted completion time for chains of unit jobs on two multi-purpose parallel
machines is NP-complete. -/
public theorem mpmParallelTwoMachinesUnitChainsWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete mpmParallelTwoMachinesUnitChainsWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk mpmParallelTwoMachinesUnitChainsWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
