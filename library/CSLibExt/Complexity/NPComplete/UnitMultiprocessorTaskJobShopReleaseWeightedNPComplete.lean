/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedHardness
import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedUnitMultiprocessorTaskJobShopReleaseWeightedMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `JMPT2|r_i;p_ij=1|Σw_iC_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted

/-- The two-processor unit-time multiprocessor-task job shop with release dates and a bound on
total weighted completion time is NP-complete. -/
public theorem unitMultiprocessorTaskJobShopReleaseWeighted_npComplete :
    Cslib.Complexity.NPComplete unitMultiprocessorTaskJobShopReleaseWeightedDec :=
  Cslib.Complexity.NPComplete.mk unitMultiprocessorTaskJobShopReleaseWeighted_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitMultiprocessorTaskJobShopReleaseWeighted)

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted
