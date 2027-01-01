/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionSatDecPolyManyOneRedMultiPurposeJobShopThreeJobsTotalCompletion
import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionMultiPurposeJobShopThreeJobsTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `JMPM3|n=3|ΣC_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

/-- The three-machine multipurpose job shop with three jobs and a bound on total completion time
is NP-complete. -/
public theorem multiPurposeJobShopThreeJobsTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete multiPurposeJobShopThreeJobsTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk multiPurposeJobShopThreeJobsTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiPurposeJobShopThreeJobsTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
