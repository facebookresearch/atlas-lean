/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeRoot

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeRoot

open Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- The root solves the defining equation and rounds to the published `0.8399`.
example : jinThreeRootFun jinThreeV₂ = 1 := jinThreeRootFun_jinThreeV₂

example : |jinThreeV₂ - 8399 / 10000| < 5 / 100000 := by
  have h := jinThreeV₂_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

-- The published decimal `0.8399` itself is not a root: the equation is above `1` there.
example : jinThreeRootFun (8399 / 10000) ≠ 1 := by
  have hy : |1 - jinThreeRootArg (8399 / 10000)| < 1 := by
    norm_num [jinThreeRootArg, jinThreeV₁, abs_lt]
  have h := taylor_le_log hy
  have hc : (0 : ℝ) < jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) := by
    unfold jinThreeV₁; norm_num
  refine ne_of_gt ?_
  unfold jinThreeRootFun
  calc (1 : ℝ) < 8399 / 10000 + jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) *
        (-(∑ i ∈ Finset.range 3, (1 - jinThreeRootArg (8399 / 10000)) ^ (i + 1) / (i + 1)) -
          |1 - jinThreeRootArg (8399 / 10000)| ^ 4 /
            (1 - |1 - jinThreeRootArg (8399 / 10000)|)) := by
        norm_num [jinThreeRootArg, jinThreeV₁, Finset.sum_range_succ, abs_of_neg, abs_of_pos]
    _ ≤ _ := by gcongr

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.exists_jinThreeRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_jinThreeRoot

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeRoot
