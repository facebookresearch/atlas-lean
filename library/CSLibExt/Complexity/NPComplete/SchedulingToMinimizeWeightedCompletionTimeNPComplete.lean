/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeHardness
import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

/-- **SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete.** The decision problem belongs
to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem schedulingToMinimizeWeightedCompletionTime_npComplete :
    Cslib.Complexity.NPComplete schedulingToMinimizeWeightedCompletionTimeDec :=
  Cslib.Complexity.NPComplete.mk schedulingToMinimizeWeightedCompletionTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_schedulingToMinimizeWeightedCompletionTime)

end MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime
