/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: three-job flow shops with multiprocessor tasks
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

/-- The makespan decision problem for three-job flow shops with multiprocessor tasks is NP-complete.
-/
public theorem multiprocessorTaskFlowShopThreeJobs_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskFlowShopThreeJobsDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskFlowShopThreeJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskFlowShopThreeJobs)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
