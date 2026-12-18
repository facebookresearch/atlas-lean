/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticQLearning.LearningRateWeights

/-!
# Learning-rate weights of optimistic Q-learning: tests

* For `H = 1` the learning rates are `α_1 = 1`, `α_2 = 2/3` and `α_3 = 1/2`, and the weights of
  three updates are `α_3^0 = 0`, `α_3^1 = 1/6`, `α_3^2 = 1/3` and `α_3^3 = 1/2`, which sum to one.
* The hypothesis `1 ≤ H` of `learningRateWeight_properties` is satisfiable: for `H = 1` its last
  clause gives `∑_{t ≥ 1} α_t^1 = 2` as a `tsum`, and its bound on the largest weight gives
  `α_3^3 ≤ 2/3`.
* Without `1 ≤ H` the bound on the largest weight fails: for `H = 0`, `α_1^1 = 1 > 2H/1 = 0`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticQLearning

open Finset Cslib.MachineLearning.OptimisticQLearning

/-! ## The weights of three updates for `H = 1` -/

example : learningRate 1 1 = 1 := by norm_num [learningRate]

example : learningRate 1 2 = 2 / 3 := by norm_num [learningRate]

example : learningRate 1 3 = 1 / 2 := by norm_num [learningRate]

/-- `α_3^0 = (1 - α_1)(1 - α_2)(1 - α_3) = 0`. -/
example : learningRateWeight 1 3 0 = 0 := by
  rw [learningRateWeight, show Ioc 0 3 = {1, 2, 3} by decide]
  norm_num [learningRate]

/-- `α_3^1 = α_1 (1 - α_2)(1 - α_3) = 1/6`. -/
example : learningRateWeight 1 3 1 = 1 / 6 := by
  rw [learningRateWeight, show Ioc 1 3 = {2, 3} by decide]
  norm_num [learningRate]

/-- `α_3^2 = α_2 (1 - α_3) = 1/3`. -/
example : learningRateWeight 1 3 2 = 1 / 3 := by
  rw [learningRateWeight, show Ioc 2 3 = {3} by decide]
  norm_num [learningRate]

/-- `α_3^3 = α_3 = 1/2`. -/
example : learningRateWeight 1 3 3 = 1 / 2 := by
  rw [learningRateWeight, show Ioc 3 3 = ∅ by decide]
  norm_num [learningRate]

/-- The weights of three updates sum to one, computed term by term. -/
example : ∑ i ∈ Icc 1 3, learningRateWeight 1 3 i = 1 := by
  rw [show Icc 1 3 = {1, 2, 3} by decide, sum_insert (by decide), sum_pair (by decide),
    learningRateWeight, learningRateWeight, learningRateWeight, show Ioc 1 3 = {2, 3} by decide,
    show Ioc 2 3 = {3} by decide, show Ioc 3 3 = ∅ by decide]
  norm_num [learningRate]

/-! ## The theorem at `H = 1` -/

/-- Every fixed target gets total weight `1 + 1/H = 2` over all later updates when `H = 1`. -/
example : ∑' k : ℕ, learningRateWeight 1 (1 + k) 1 = 2 := by
  rw [((learningRateWeight_properties le_rfl).2.2.2.2 1 le_rfl).tsum_eq]
  norm_num

/-- The largest weight of three updates is at most `2H/3 = 2/3` when `H = 1`. -/
example : learningRateWeight 1 3 3 ≤ 2 / 3 := by
  have h := ((learningRateWeight_properties le_rfl).2.2.2.1 3 (by norm_num)).1
  rw [sup'_le_iff] at h
  have h3 := h 3 (by simp)
  norm_num at h3
  exact h3

/-! ## The hypothesis `1 ≤ H` is needed -/

/-- For `H = 0` a single update puts weight `α_1 = 1` on its target, more than `2H/1 = 0`. -/
example : ¬ learningRateWeight 0 1 1 ≤ 2 * 0 / (1 : ℕ) := by
  rw [learningRateWeight, show Ioc 1 1 = ∅ by decide]
  norm_num [learningRate]

end CSLibExtTest.MachineLearning.OptimisticQLearning
