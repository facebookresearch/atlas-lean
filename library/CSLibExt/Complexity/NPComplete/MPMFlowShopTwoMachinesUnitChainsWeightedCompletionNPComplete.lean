/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `FMPM2|chains;p_ij=1|Σw_iC_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

/-- The two-machine unit-time multipurpose flow shop with chain precedence and a bound on total
weighted completion time is NP-complete. -/
public theorem mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
