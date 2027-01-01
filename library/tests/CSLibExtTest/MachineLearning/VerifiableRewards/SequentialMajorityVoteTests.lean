/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.SequentialMajorityVote
import Mathlib.Tactic

/-!
# Sequential majority vote: tests

* `k = 2` and `p = 4/5`: the majority of three votes is right with probability `0.896`, in both
  forms, and the sequential vote needs `2.32` samples on average instead of `3`; the bound
  `k / max(p, 1 - p)` gives `2.5`.
* `p = 1`: the sequential vote needs exactly `k` samples on average.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SequentialMajorityVoteTests

open Finset Cslib.MachineLearning.VerifiableRewards.SequentialMajorityVote

/-! ### `k = 2`, `p = 4/5` -/

example : ∑ v : Fin (2 * 2 - 1) → Bool, (∏ i, voteWeight (4 / 5) (v i)) *
    (if 2 ≤ rightVotes v (2 * 2 - 1) then 1 else 0) = 112 / 125 := by
  rw [(sum_prod_mul_stopTime (k := 2) (by norm_num) (4 / 5)).1]
  simp [sum_range_succ]
  norm_num

example : ∑ v : Fin (2 * 2 - 1) → Bool, (∏ i, voteWeight (4 / 5) (v i)) *
    (if 2 ≤ rightVotes v (2 * 2 - 1) then 1 else 0) = 112 / 125 := by
  rw [(sum_prod_mul_stopTime (k := 2) (by norm_num) (4 / 5)).2.1]
  simp [sum_Ico_succ_top]
  norm_num

example : ∑ v : Fin (2 * 2 - 1) → Bool, (∏ i, voteWeight (4 / 5) (v i)) *
    (stopTime 2 2 v : ℝ) = 58 / 25 := by
  rw [(sum_prod_mul_stopTime (k := 2) (by norm_num) (4 / 5)).2.2.1]
  simp [sum_range_succ]
  norm_num

example : (2 : ℝ) / max (4 / 5) (1 - 4 / 5) = 5 / 2 := by
  rw [max_eq_left (by norm_num)]
  norm_num

/-! ### `p = 1` -/

example (k : ℕ) (hk : 1 ≤ k) : ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight 1 (v i)) *
    (stopTime k k v : ℝ) = k := by
  rw [(sum_prod_mul_stopTime hk 1).2.2.1, sum_eq_single 0]
  · simp [zero_pow (by omega : k ≠ 0)]
  · intro j _ hj
    simp [zero_pow hj, zero_pow (by omega : k ≠ 0)]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

end CSLibExtTest.MachineLearning.VerifiableRewards.SequentialMajorityVoteTests
