/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionSatDecPolyManyOneRedTwoProcessorTaskSizeWeightedCompletion
import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionTwoProcessorTaskSizeWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR SCHEDULING WITH TASK SIZES, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

/-- **TWO-PROCESSOR SCHEDULING WITH TASK SIZES, WEIGHTED COMPLETION TIME is NP-complete.** The
decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: C.-Y. Lee and X. Cai, "Scheduling one and two-processor tasks on two parallel
processors", IIE Transactions 31 (1999), 445-455, doi:10.1080/07408179908969847 (only the
abstract was available).

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `pmpt_nop`
(multiprocessor tasks on parallel processors, without preemption), entry `P2|size_i|Σw_iC_i`
(minimal NP-hard in the strong sense, citing Lee and Cai 1999). -/
public theorem twoProcessorTaskSizeWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete twoProcessorTaskSizeWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorTaskSizeWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorTaskSizeWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion
