/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `JMPM2|p_ij=1|Σw_iT_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

/-- The two-machine unit-time multipurpose job shop with a bound on total weighted tardiness is
NP-complete. -/
public theorem multiPurposeUnitJobShopWeightedTardiness_npComplete :
    Cslib.Complexity.NPComplete multiPurposeUnitJobShopWeightedTardinessDec :=
  Cslib.Complexity.NPComplete.mk multiPurposeUnitJobShopWeightedTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiPurposeUnitJobShopWeightedTardiness)

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
