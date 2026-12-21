/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserveBenchmark

/-! # Checks for the best anonymous reserve revenue in the three-buyer instance

The benchmark is exactly `1` and both finite tops attain it. Strictly above every finite top the
second-highest tail is `0` while the expected receipt is `r / (r + 1)`: positive, increasing to
`1`, never equal to it. The point-mass top is a root of the reserve equation chosen in a bracket;
its uniqueness is not used.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserveBenchmark

-- Positive: the benchmark is exactly `1`, attained at both finite tops.
example : anonymousReserveBenchmark jinThreeLaws = 1 := by
  rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]

example : anonymousReserveRevenue jinThreeLaws (15699 / 10000) =
    anonymousReserveBenchmark jinThreeLaws ∧
      anonymousReserveRevenue jinThreeLaws jinThreeV₂ = anonymousReserveBenchmark jinThreeLaws := by
  rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]
  exact ⟨jinThree_anonymousReserveRevenue_v₁, jinThree_anonymousReserveRevenue_v₂⟩

-- Limit control: above the tops the second-highest tail is zero but the revenue is `2/3`.
example : Measure.pi jinThreeLaws {b | 2 < secondHighestBid b} = 0 ∧
    anonymousReserveRevenue jinThreeLaws 2 = ENNReal.ofReal (2 / 3) := by
  refine ⟨jinThree_secondTail_eq_zero (by norm_num), ?_⟩
  rw [jinThree_anonymousReserveRevenue_of_gt_top (by norm_num)]
  norm_num

-- Limit control: far above the tops the revenue approaches `1` but stays below it.
example : anonymousReserveRevenue jinThreeLaws 999 = ENNReal.ofReal (999 / 1000) ∧
    anonymousReserveRevenue jinThreeLaws 999 < anonymousReserveBenchmark jinThreeLaws := by
  refine ⟨?_, ?_⟩
  · rw [jinThree_anonymousReserveRevenue_of_gt_top (by norm_num)]
    norm_num
  · rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]
    exact jinThree_anonymousReserveRevenue_lt_one (by norm_num)

-- Global maximum versus tail limit: the same value `1` is attained at both finite tops and by no
-- reserve strictly above them.
example : anonymousReserveRevenue jinThreeLaws (15699 / 10000) =
      anonymousReserveBenchmark jinThreeLaws ∧
    anonymousReserveRevenue jinThreeLaws jinThreeV₂ = anonymousReserveBenchmark jinThreeLaws ∧
    ∀ r, 15699 / 10000 < r →
      anonymousReserveRevenue jinThreeLaws r ≠ anonymousReserveBenchmark jinThreeLaws := by
  rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]
  exact ⟨jinThree_anonymousReserveRevenue_v₁, jinThree_anonymousReserveRevenue_v₂,
    fun r hr => (jinThree_anonymousReserveRevenue_lt_one hr).ne⟩

-- The tail limit is approached: for every `ε > 0` some reserve above the tops earns more than
-- `1 - ε`.
example {ε : ℝ} (hε : 0 < ε) : ∃ r, 15699 / 10000 < r ∧
    ENNReal.ofReal (1 - ε) < anonymousReserveRevenue jinThreeLaws r := by
  have hinv : 0 < 1 / ε := by positivity
  have hmul : ε * (1 / ε) = 1 := by field_simp
  refine ⟨1 / ε + 2, by linarith, ?_⟩
  rw [jinThree_anonymousReserveRevenue_of_gt_top (by linarith),
    ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) (by linarith)),
    lt_div_iff₀ (by linarith)]
  nlinarith

-- The point-mass top is a root of the reserve equation in the bracket `(0.83985, 0.83995)`.
example : jinThreeV₂ ∈ Ioo (16797 / 20000 : ℝ) (16799 / 20000) ∧ jinThreeRootFun jinThreeV₂ = 1 :=
  ⟨jinThreeV₂_mem, exists_jinThreeRoot.choose_spec.2⟩

-- The shifted law above the tops: the reserve `3` earns `3/4` in expectation, not `1`.
example : anonymousReserveRevenue jinThreeLaws 3 = ENNReal.ofReal (3 / 4) ∧
    anonymousReserveRevenue jinThreeLaws 3 < 1 := by
  refine ⟨?_, jinThree_anonymousReserveRevenue_lt_one (by norm_num)⟩
  rw [jinThree_anonymousReserveRevenue_of_gt_top (by norm_num)]
  norm_num

-- The two finite tops come from the actual laws, `v₂ < v₁`, and both are nonnegative.
example : reserveTops jinThreeKinds = {15699 / 10000, jinThreeV₂} ∧ jinThreeV₂ < 15699 / 10000 ∧
    ∀ v ∈ reserveTops jinThreeKinds, 0 ≤ v := by
  refine ⟨jinThree_reserveTops, jinThreeV₂_lt_top, fun v hv => ?_⟩
  rw [jinThree_reserveTops] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · norm_num
  · exact jinThreeV₂_nonneg

/-! ## Axioms -/

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_anonymousReserveBenchmark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinThree_anonymousReserveBenchmark_eq

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_anonymousReserveRevenue_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinThree_anonymousReserveRevenue_lt_one

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserveBenchmark
