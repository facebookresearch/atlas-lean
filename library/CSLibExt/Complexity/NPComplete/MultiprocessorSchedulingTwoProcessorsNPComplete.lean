/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors
import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessorsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: multiprocessor scheduling with two processors
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors

/-- The makespan decision problem for scheduling on two identical processors is NP-complete. -/
public theorem multiprocessorSchedulingTwoProcessors_npComplete :
    Cslib.Complexity.NPComplete multiprocessorSchedulingTwoProcessorsDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorSchedulingTwoProcessors_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorSchedulingTwoProcessors)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors
