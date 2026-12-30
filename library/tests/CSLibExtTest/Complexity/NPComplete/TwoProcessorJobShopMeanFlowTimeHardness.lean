/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests of the reduction to two-processor job-shop mean flow time -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

open Cslib.Complexity

-- Together with membership in NP, the reduction gives NP-completeness.
example : NPComplete twoProcessorJobShopMeanFlowTimeDec :=
  ⟨twoProcessorJobShopMeanFlowTime_mem_NP, .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoProcessorJobShopMeanFlowTime⟩

-- The empty list has the empty half. Its shop has the gate and one item for each of the two zeros
-- of the padding.
example : shop [] =
    (2, [[(1, 2), (4, 1), (1, 2), (15, 1)], [(1, 1), (4, 2)], [(1, 1), (4, 2)]], 36) := rfl

-- The intended schedule of that shop: the gate never waits, and each batch is one item.
example : TwoProcessorJobShopMeanFlowTimeFeasible (shop []) :=
  ⟨fun t => ([[0, 1, 5, 6], [0, 1], [5, 6]].getD t.1 []).getD t.2 0, by decide, by decide,
    by decide, fun j => [21, 5, 10].getD j 0, by decide, by decide⟩

-- An odd total gives a well-formed no-instance.
example : WellFormed (shop [0, 3]) ∧ ¬ TwoProcessorJobShopMeanFlowTimeFeasible (shop [0, 3]) := by
  refine ⟨shop_wellFormed _, fun h => ?_⟩
  obtain ⟨s, -, hs⟩ := (shop_feasible_iff _).mp h
  simp at hs
  omega

-- The first and the last entry are a half of `[1, 3, 2]`.
example : TwoProcessorJobShopMeanFlowTimeFeasible (shop [1, 3, 2]) :=
  (shop_feasible_iff _).mpr ⟨[1, 2], by decide, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
