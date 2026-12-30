/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanHardness
import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: unit jobs with precedence constraints on multi-purpose parallel machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan

/-- The makespan decision problem for unit jobs with precedence constraints on multi-purpose
parallel machines is NP-complete. -/
public theorem multipurposeParallelPrecedenceMakespan_npComplete :
    Cslib.Complexity.NPComplete multipurposeParallelPrecedenceMakespanDec :=
  Cslib.Complexity.NPComplete.mk multipurposeParallelPrecedenceMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelPrecedenceMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan
