/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `FMPT2|chains;p_ij=1|Σw_iC_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

/-- The two-machine unit-time multiprocessor-task flow shop with chain precedence and a bound on
total weighted completion time is NP-complete. -/
public theorem mptFlowShopTwoMachinesUnitChainsWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk mptFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mptFlowShopTwoMachinesUnitChainsWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
