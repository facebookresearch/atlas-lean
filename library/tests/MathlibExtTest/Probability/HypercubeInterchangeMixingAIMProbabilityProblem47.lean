/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HypercubeInterchangeMixingAIMProbabilityProblem47

namespace MathlibExtTest.Probability.HypercubeInterchangeMixingAIMProbabilityProblem47

open MathlibExt.Probability.HypercubeInterchangeMixingAIMProbabilityProblem47Wanted

example : ∃ c : ℝ, 0 < c ∧
    4 * c ≤ interchangeMixingTime 4 ∧ 16 * c ≤ interchangeMixingTime 16 := by
  obtain ⟨c, hc, h⟩ := interchangeMixingTime_linear_lower
  exact ⟨c, hc, by simpa [mul_comm] using h 4 (by decide),
    by simpa [mul_comm] using h 16 (by decide)⟩

example : interchangeDistToUniform 1 0 = 1 / 2 := by simp [interchangeDistToUniform_one]

example : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    interchangeMixingTime (2 * n) ≤ K * interchangeMixingTime n := by
  obtain ⟨c, C, hc, hC, h⟩ := hypercubeInterchangeMixingOrder_holds
  refine ⟨2 * C / c, by positivity, fun n hn => ?_⟩
  apply ((h (2 * n) (by omega)).2).trans
  have hlo := mul_le_mul_of_nonneg_left (h n hn).1 (by positivity : 0 ≤ 2 * C / c)
  convert hlo using 1
  push_cast
  field_simp

example : 0 < interchangeMixingTime 1 := by
  rw [interchangeMixingTime_one]
  linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]

end MathlibExtTest.Probability.HypercubeInterchangeMixingAIMProbabilityProblem47
