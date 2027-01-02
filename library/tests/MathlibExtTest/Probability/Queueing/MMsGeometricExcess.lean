/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.MMsGeometricExcess
import Mathlib.Tactic.NormNum

/-! # Tests for the number waiting in a two-server queue -/

public section

namespace ProbabilityTheory.QueueingTest

/-- **Geometric excess above the busy-server threshold in the M/M/s queue.** For two servers at
unit arrival and service rates, the threshold mass is $1/6$, the first two busy tails are $1/3$
and $1/6$, and the conditional mass at one and conditional mean are $1/4$ and $1$. -/
theorem twoServerHalfLoad : ∃ π : ℕ → ℝ, IsMMsBalanceDistribution 2 1 1 π ∧ π 2 = 1 / 6 ∧
    (∑' k : ℕ, π (2 + k)) = 1 / 3 ∧ (∑' k : ℕ, π (3 + k)) = 1 / 6 ∧
    π 3 / (∑' k : ℕ, π (2 + k)) = 1 / 4 ∧
    (∑' j : ℕ, (j : ℝ) * (π (2 + j) / (∑' k : ℕ, π (2 + k)))) = 1 := by
  have hbalance := mms_balance_distribution 2 (by decide) (arrival := 1) (service := 1)
    (by norm_num) (by norm_num)
  obtain ⟨π, hπ⟩ := hbalance.1.mpr (by norm_num)
  obtain ⟨-, hprefix, -, hnorm⟩ := hbalance.2 π hπ
  have hrecip : 1 / π 0 = 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hnorm
    simpa only [one_div] using hnorm
  have hzero : π 0 = 1 / 3 := by simpa [one_div] using congrArg Inv.inv hrecip
  have htwo := hprefix 2 le_rfl
  norm_num [hzero, Nat.factorial_succ] at htwo
  obtain ⟨htail, -, hpositive⟩ := mms_geometric_excess (by decide) (by norm_num) (by norm_num)
    (by norm_num) hπ
  obtain ⟨-, hcond, hmean⟩ := hpositive (by norm_num)
  refine ⟨π, hπ, htwo, ?_, ?_, ?_, ?_⟩
  · convert (htail 0).tsum_eq using 1
    norm_num [htwo]
  · convert (htail 1).tsum_eq using 1
    norm_num [htwo]
  · convert hcond 1 using 1
    norm_num
  · convert hmean.tsum_eq using 1
    norm_num

/-- **Geometric excess above the busy-server threshold in the M/M/s queue.** For two servers
with unit service rate and no arrivals, every tail at or above the threshold has mass zero. -/
theorem twoServerZeroArrivals : ∃ π : ℕ → ℝ, IsMMsBalanceDistribution 2 0 1 π ∧
    ∀ m : ℕ, (∑' k : ℕ, π (2 + m + k)) = 0 := by
  obtain ⟨π, hπ⟩ := (mms_balance_distribution 2 (by decide) (arrival := 0) (service := 1)
    (by norm_num) (by norm_num)).1.mpr (by norm_num)
  exact ⟨π, hπ, (mms_geometric_excess (by decide) (by norm_num) (by norm_num)
    (by norm_num) hπ).2.1 rfl⟩

end ProbabilityTheory.QueueingTest
