/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logic.RandomFunctionalPigeonholeResolutionResolutionLengthLowerBound

namespace CSLibExtTest.Logic.RandomFunctionalPigeonholeResolutionResolutionLengthLowerBound

open MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted Filter

-- Quadratically many pigeons give a lower bound exponential in the square root of n.
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    9 / 10 < longRefutationProbability (n ^ 2) n 4096
      (Real.exp (c * Real.sqrt n)) := by
  obtain ⟨c, hc, h⟩ := resolution_length_lower_bound 2 le_rfl (1 / 2) (by norm_num)
  refine ⟨c, hc, ?_⟩
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hd : leftDegree 2 (1 / 2) = 4096 := by norm_num [leftDegree]
  simpa only [he, hd, Real.sqrt_eq_rpow] using
    h.eventually (lt_mem_nhds (by norm_num : (9 : ℝ) / 10 < 1))

-- At the boundary the length threshold is a constant strictly greater than one.
example : ∃ L : ℝ, 1 < L ∧
    Tendsto (fun n : ℕ => longRefutationProbability (n ^ 3) n (leftDegree 3 1) L)
      atTop (nhds 1) := by
  obtain ⟨c, hc, h⟩ := resolution_length_lower_bound 3 (by decide) 1 one_pos
  exact ⟨Real.exp c, Real.one_lt_exp_iff.mpr hc, by simpa using h⟩

-- Above the boundary the exponent can be written using division by n.
example : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => longRefutationProbability (n ^ 4) n 1024 (Real.exp (c / n)))
      atTop (nhds 1) := by
  obtain ⟨c, hc, h⟩ := resolution_length_lower_bound 4 (by decide) 2 (by norm_num)
  have hd : leftDegree 4 2 = 1024 := by norm_num [leftDegree]
  refine ⟨c, hc, ?_⟩
  simpa only [hd, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv] using h

end CSLibExtTest.Logic.RandomFunctionalPigeonholeResolutionResolutionLengthLowerBound
