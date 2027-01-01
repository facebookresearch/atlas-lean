/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsHardness
import CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: late jobs in unit-time open shops with multi-purpose machines and release dates
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs

/-- Bounding the number of late jobs in a unit-time open shop with multi-purpose machines and
release dates is NP-complete. -/
public theorem multipurposeUnitOpenShopReleaseLateJobs_npComplete :
    Cslib.Complexity.NPComplete multipurposeUnitOpenShopReleaseLateJobsDec :=
  Cslib.Complexity.NPComplete.mk multipurposeUnitOpenShopReleaseLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeUnitOpenShopReleaseLateJobs)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs
