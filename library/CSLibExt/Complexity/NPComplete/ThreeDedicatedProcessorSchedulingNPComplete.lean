/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingHardness
import CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-DEDICATED PROCESSOR SCHEDULING is NP-complete

## References

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
  tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272,
  doi:10.1016/0166-218X(94)90012-4, Theorem 2.3.
- J. Błażewicz, P. Dell'Olmo, M. Drozdowski and M. G. Speranza, "Scheduling multiprocessor tasks
  on three dedicated processors", Information Processing Letters 41 (1992), 275-280,
  doi:10.1016/0020-0190(92)90172-R.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, entry MINIMUM
  3-DEDICATED PROCESSOR SCHEDULING.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling

/-- The decision problem 3-DEDICATED PROCESSOR SCHEDULING belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it. -/
public theorem threeDedicatedProcessorScheduling_npComplete :
    Cslib.Complexity.NPComplete threeDedicatedProcessorSchedulingDec :=
  Cslib.Complexity.NPComplete.mk threeDedicatedProcessorScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeDedicatedProcessorScheduling)

end MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling
