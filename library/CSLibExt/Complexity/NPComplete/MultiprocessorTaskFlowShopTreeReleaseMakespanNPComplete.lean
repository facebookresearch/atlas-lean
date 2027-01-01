/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanMultiprocessorTaskFlowShopTreeReleaseMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `FMPT|tree;r_i;p_ij=1|C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan

/-- The unit-time multiprocessor-task flow shop with tree precedence, release dates and a makespan
bound is NP-complete. -/
public theorem multiprocessorTaskFlowShopTreeReleaseMakespan_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskFlowShopTreeReleaseMakespanDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskFlowShopTreeReleaseMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeReleaseMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan
