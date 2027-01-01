/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareHardness
import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM NASH SOCIAL WELFARE with additive valuations is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare

/-- MAXIMUM NASH SOCIAL WELFARE with additive valuations is NP-complete. -/
public theorem maximumNashSocialWelfare_npComplete :
    Cslib.Complexity.NPComplete maximumNashSocialWelfareDec :=
  Cslib.Complexity.NPComplete.mk maximumNashSocialWelfare_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumNashSocialWelfare)

end MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
