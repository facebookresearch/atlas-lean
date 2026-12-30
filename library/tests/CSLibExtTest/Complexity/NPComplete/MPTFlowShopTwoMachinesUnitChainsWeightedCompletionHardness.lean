/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Hardness and NP membership for two-machine MPT flow shops with weighted completion times
-/

namespace CSLibExtTest.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

example : NPComplete mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec :=
  NPComplete.mk mptFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_mptFlowShopTwoMachinesUnitChainsWeightedCompletion)

end CSLibExtTest.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
