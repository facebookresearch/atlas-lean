/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.VerifiableRewards.RepeatedComparison

/-!
# Comparing the current answer with a new one, again and again: tests

* With `p = 1/4`, `a = 3/4` and start `1/4`, the limit is `1/2`, the odds `1/3` are multiplied by
  `1`, `11/7`, `103/51`, … and by `3` in the limit, the criterion separates the targets `1/2` and
  `3/4`, and `3/4` is never reached.
* A judge right half of the time changes nothing from the start `p`.
* A degenerate case, `p = 0` and `a = 1`: nothing ever changes from the start `0`.
* A perfect judge: after two rounds from `1/2`, the kept answer is right with probability `7/8`.
-/

public section

namespace CSLibExtTest.MachineLearning.VerifiableRewards.RepeatedComparisonTests

open Filter Topology Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.VerifiableRewards.RepeatedComparison

-- With `p = 1/4` and `a = 3/4` the fixed value is `1/2`.
theorem keptRightFixed_quarter : keptRightFixed (1 / 4) (3 / 4) = 1 / 2 := by
  norm_num [keptRightFixed]

-- With `p = 1/4` and `a = 3/4`, the recursion tends to `1/2` from every real start,
-- and the odds of the limit are `(1/3) · 3 = 1`.
example (x₀ : ℝ) : Tendsto (keptRight (1 / 4) (3 / 4) x₀) atTop (𝓝 (1 / 2)) ∧
    keptRightFixed (1 / 4) (3 / 4) / (1 - keptRightFixed (1 / 4) (3 / 4)) = 1 := by
  obtain ⟨-, hlim, hodds⟩ := keptRight_tendsto (1 / 4) (3 / 4) x₀ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [keptRightFixed_quarter] at hlim
  refine ⟨hlim, ?_⟩
  rw [hodds]
  norm_num

-- With `p = 1/4` and `a = 3/4`, from the start `1/4`, the first rounds give `11/32` and `103/256`:
-- the odds `1/3` are multiplied by `11/7` and `103/51`.
example : keptRight (1 / 4) (3 / 4) (1 / 4) 1 = 11 / 32 ∧
    keptRight (1 / 4) (3 / 4) (1 / 4) 2 = 103 / 256 := by
  norm_num [keptRight]

-- With `p = 1/4` and `a = 3/4`, the target `1/2` is within the limit and the target `3/4` is not.
example : (1 / 2 : ℝ) ≤ keptRightFixed (1 / 4) (3 / 4) ∧
    ¬ (3 / 4 : ℝ) ≤ keptRightFixed (1 / 4) (3 / 4) := by
  have h := (keptRight_rounds (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.1 (by norm_num)
  rw [h, h]
  norm_num

-- With `p = 1/4` and `a = 3/4`, from the start `1/4` no number of rounds reaches `3/4`.
example (n : ℕ) : keptRight (1 / 4) (3 / 4) (1 / 4) n < 3 / 4 := by
  obtain ⟨h1, -⟩ := keptRight_rounds (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have := (h1 (by norm_num)).2 n
  rw [keptRightFixed_quarter] at this
  linarith

-- A judge right half of the time changes nothing from the start `p`.
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : keptRight p (1 / 2) p n = p := by
  obtain ⟨h1, h2, -⟩ := keptRight_rounds p (1 / 2) hp0 hp1 (by norm_num) (by norm_num)
  exact le_antisymm ((h2 le_rfl) (Nat.zero_le n)) ((h1 le_rfl).1 (Nat.zero_le n))

-- With `p = 0` and `a = 1`, so `λ = 0`, the kept answer stays wrong from the start `0`.
example (n : ℕ) : keptRight 0 1 0 n = 0 := by
  obtain ⟨h1, -⟩ := keptRight_rounds 0 1 le_rfl zero_le_one zero_le_one le_rfl
  obtain ⟨hmono, hle⟩ := h1 (by norm_num)
  have hfix : keptRightFixed 0 1 = 0 := by simp [keptRightFixed]
  have := hle n
  rw [hfix] at this
  exact le_antisymm this (hmono (Nat.zero_le n))

-- A perfect judge: from `1/2`, after two rounds the kept answer is right with probability
-- `passAtK 3 (1/2) = 7/8`.
example : keptRight (1 / 2) 1 (1 / 2) 2 = 7 / 8 := by
  rw [(keptRight_rounds (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) le_rfl).2.2.2.2.1 rfl 2,
    passAtK]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.RepeatedComparisonTests
