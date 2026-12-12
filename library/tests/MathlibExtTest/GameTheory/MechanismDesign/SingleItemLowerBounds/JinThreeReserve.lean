/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserve

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserve

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- Both candidate reserves earn exactly `1`, as Jin et al. state.
example : ∫ b, reserveReceipt jinThreeV₂ b ∂Measure.pi jinThreeLaws = 1 :=
  jinThree_reserveRevenue_v₂

-- The second-highest-value tail at `t = 1`, between `v₂` and `v₁`: only the first two buyers
-- can exceed `1`, with probability `r₁ / (2 (1 + r₁))`.
example : Measure.pi jinThreeLaws {b | 1 < secondHighestBid b} =
    ENNReal.ofReal (jinThreeθ₁.r / ((1 + 1) * (1 + jinThreeθ₁.r))) :=
  jinThree_secondTail_eq (by linarith [jinThreeV₂_mem.2]) (by norm_num)

-- Above `v₁` the tail vanishes.
example : Measure.pi jinThreeLaws {b | 2 < secondHighestBid b} = 0 :=
  jinThree_secondTail_eq_zero (by norm_num)

-- The reserve `v₂` sells with probability one: the third buyer's atom sits at `v₂`.
example : Measure.pi jinThreeLaws {b | jinThreeV₂ ≤ highestBid b} = 1 := jinThree_sale_v₂

-- The strict second-highest tail at `t = 1` is not the full mass.
example : Measure.pi jinThreeLaws {b | 1 < secondHighestBid b} ≠ 1 := by
  rw [jinThree_secondTail_eq (by linarith [jinThreeV₂_mem.2]) (by norm_num), ne_eq,
    ENNReal.ofReal_eq_one, jinThreeθ₁_r]
  norm_num

-- At the upper endpoint itself the *strict* second-highest tail vanishes.
example : Measure.pi jinThreeLaws {b | 15699 / 10000 < secondHighestBid b} = 0 :=
  jinThree_secondTail_eq_zero le_rfl

-- The interval strictly below the upper endpoint has a genuinely positive tail at 1.
example : 0 < Measure.pi jinThreeLaws {b | 1 < secondHighestBid b} := by
  rw [jinThree_secondTail_eq (by linarith [jinThreeV₂_mem.2]) (by norm_num)]
  apply ENNReal.ofReal_pos.mpr
  have hr : 0 < jinThreeθ₁.r := jinThreeθ₁.r_pos
  positivity

example : (∫ b, reserveReceipt (15699 / 10000) b ∂Measure.pi jinThreeLaws) = 1 ∧
    (∫ b, reserveReceipt jinThreeV₂ b ∂Measure.pi jinThreeLaws) = 1 :=
  jinThree_reserveRevenue_candidates

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_reserveRevenue_v₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinThree_reserveRevenue_v₂

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserve
