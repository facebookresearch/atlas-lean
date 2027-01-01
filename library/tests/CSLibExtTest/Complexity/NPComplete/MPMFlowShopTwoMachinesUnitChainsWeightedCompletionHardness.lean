/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction to the MPM flow shop `FMPM2|chains;p_ij=1|Σw_iC_i`
-/

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

-- Membership in NP and the reduction from SAT are about the same decision problem, so together
-- they give NP-completeness.
example : NPComplete mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec :=
  NPComplete.mk mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsWeightedCompletion)
