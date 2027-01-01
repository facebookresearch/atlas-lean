/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `JMPT3|n=3|C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

/-- The three-machine multiprocessor-task job shop with three jobs and a makespan bound is
NP-complete. -/
public theorem multiprocessorTaskJobShopThreeJobs_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskJobShopThreeJobsDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskJobShopThreeJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskJobShopThreeJobs)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
