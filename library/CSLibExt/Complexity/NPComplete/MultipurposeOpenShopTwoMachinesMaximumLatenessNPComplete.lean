/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessHardness
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessMultipurposeOpenShopTwoMachinesMaximumLatenessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: maximum lateness in open shops with two multi-purpose machines
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness

/-- Bounding maximum lateness in an open shop with two multi-purpose machines is NP-complete. -/
public theorem multipurposeOpenShopTwoMachinesMaximumLateness_npComplete :
    Cslib.Complexity.NPComplete multipurposeOpenShopTwoMachinesMaximumLatenessDec :=
  Cslib.Complexity.NPComplete.mk multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesMaximumLateness)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness
