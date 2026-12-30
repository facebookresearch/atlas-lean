/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

/-- **TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME is
NP-complete.** The decision problem over bitstrings belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: X. Cai, C.-Y. Lee and C.-L. Li, "Minimizing total completion time in two-processor task
systems with prespecified processor allocations", Naval Research Logistics 45 (1998), 231-242,
doi:10.1002/(SICI)1520-6750(199803)45:2<231::AID-NAV7>3.0.CO;2-9.

Source: J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling
multiprocessor tasks with prespecified processor allocations", Discrete Applied Mathematics 55
(1994), 259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 3.2.

Source: P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Table 11.2. -/
public theorem twoProcessorFixedAllocationTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete twoProcessorFixedAllocationTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorFixedAllocationTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorFixedAllocationTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion
