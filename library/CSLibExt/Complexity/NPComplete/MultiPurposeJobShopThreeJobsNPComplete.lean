/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsSatDecPolyManyOneRedMultiPurposeJobShopThreeJobs
import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsMultiPurposeJobShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `JMPM2|n=3|C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs

/-- The two-machine multipurpose job shop with three jobs and a makespan bound is NP-complete. -/
public theorem multiPurposeJobShopThreeJobs_npComplete :
    Cslib.Complexity.NPComplete multiPurposeJobShopThreeJobsDec :=
  Cslib.Complexity.NPComplete.mk multiPurposeJobShopThreeJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiPurposeJobShopThreeJobs)

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
