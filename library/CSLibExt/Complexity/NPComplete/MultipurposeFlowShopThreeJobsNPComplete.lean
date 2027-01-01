/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: three-job flow shops with multi-purpose machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

/-- The makespan decision problem for three-job flow shops with multi-purpose machines is
NP-complete. -/
public theorem multipurposeFlowShopThreeJobs_npComplete :
    Cslib.Complexity.NPComplete multipurposeFlowShopThreeJobsDec :=
  Cslib.Complexity.NPComplete.mk multipurposeFlowShopThreeJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeFlowShopThreeJobs)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
