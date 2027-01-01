/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsHardness
import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: serial batching with a weighted count of late jobs
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

/-- Bounding the weighted number of late jobs in serial batching is NP-complete. -/
public theorem serialBatchingWeightedLateJobs_npComplete :
    Cslib.Complexity.NPComplete serialBatchingWeightedLateJobsDec :=
  Cslib.Complexity.NPComplete.mk serialBatchingWeightedLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_serialBatchingWeightedLateJobs)

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs
