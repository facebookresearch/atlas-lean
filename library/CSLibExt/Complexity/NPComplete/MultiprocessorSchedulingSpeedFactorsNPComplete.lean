/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: multiprocessor scheduling with speed factors
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

/-- The makespan decision problem for multiprocessor scheduling with speed factors is NP-complete.
-/
public theorem multiprocessorSchedulingSpeedFactors_npComplete :
    Cslib.Complexity.NPComplete multiprocessorSchedulingSpeedFactorsDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorSchedulingSpeedFactors_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorSchedulingSpeedFactors)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
