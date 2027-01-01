/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanHardness
import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIT-TIME SCHEDULING WITH DEDICATED PROCESSOR SETS, MAKESPAN is NP-complete

## References

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
  tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272,
  doi:10.1016/0166-218X(94)90012-4, Theorem 2.5 (deciding whether an instance of `P|fixⱼ, pⱼ =
  1|C_max` has a schedule of length at most 3 is NP-hard in the strong sense).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Multiprocessor
  task problems with dedicated processors", which lists the problem as minimal NP-hard with this
  attribution.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

/-- The decision problem UNIT-TIME SCHEDULING WITH DEDICATED PROCESSOR SETS, MAKESPAN belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem unitDedicatedProcessorMakespan_npComplete :
    Cslib.Complexity.NPComplete unitDedicatedProcessorMakespanDec :=
  Cslib.Complexity.NPComplete.mk unitDedicatedProcessorMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitDedicatedProcessorMakespan)

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
