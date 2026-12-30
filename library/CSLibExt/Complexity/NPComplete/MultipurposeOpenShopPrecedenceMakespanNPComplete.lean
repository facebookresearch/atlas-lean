/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanSatDecPolyManyOneRedMultipurposeOpenShopPrecedenceMakespan
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `OMPM|prec;p_ij=1|C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

/-- The unit-time multipurpose open shop with precedence constraints and a makespan bound is
NP-complete. -/
public theorem multipurposeOpenShopPrecedenceMakespan_npComplete :
    Cslib.Complexity.NPComplete multipurposeOpenShopPrecedenceMakespanDec :=
  Cslib.Complexity.NPComplete.mk multipurposeOpenShopPrecedenceMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeOpenShopPrecedenceMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan
