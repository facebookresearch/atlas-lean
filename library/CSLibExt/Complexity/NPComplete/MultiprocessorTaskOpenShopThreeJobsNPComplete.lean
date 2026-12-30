/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsMultiprocessorTaskOpenShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `OMPT|n=3|C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs

/-- The multiprocessor-task open shop with three jobs and a makespan bound is NP-complete. -/
public theorem multiprocessorTaskOpenShopThreeJobs_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskOpenShopThreeJobsDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskOpenShopThreeJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskOpenShopThreeJobs)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs
