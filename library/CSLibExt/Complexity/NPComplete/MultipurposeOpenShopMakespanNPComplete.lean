/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `OMPM||C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan

/-- The multipurpose open shop with a makespan bound is NP-complete. -/
public theorem multipurposeOpenShopMakespan_npComplete :
    Cslib.Complexity.NPComplete multipurposeOpenShopMakespanDec :=
  Cslib.Complexity.NPComplete.mk multipurposeOpenShopMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeOpenShopMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
