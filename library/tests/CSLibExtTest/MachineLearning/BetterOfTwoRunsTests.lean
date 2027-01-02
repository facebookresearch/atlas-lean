/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BetterOfTwoRuns
import Mathlib.Tactic.NormNum

/-!
# Tests for the better of two runs that guess

* For a test of $1$ question the better score has the mean $3/4$, and for $2$ questions the mean
  $11/8$.
* For a test of $100$ questions the excess over $50$ lies between $2.5$ and $3.6$ questions.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.BetterOfTwoRuns

open Cslib.MachineLearning.BetterOfTwoRuns

/-- For a test of $1$ question the better score has the mean $3/4$, and for $2$ questions the mean
$11/8$. -/
example : meanBetterScore 1 = 3 / 4 ∧ meanBetterScore 2 = 11 / 8 := by
  rw [meanBetterScore_eq, meanBetterScore_eq]
  norm_num [Nat.choose]

/-- For a test of $100$ questions the excess over $50$ lies between $2.5$ and $3.6$ questions. -/
example : 2.5 ≤ meanBetterScore 100 - 50 ∧ meanBetterScore 100 - 50 ≤ 3.6 := by
  obtain ⟨h1, h2⟩ := meanBetterScore_bounds 100
  have hs1 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : √(2 * 100 : ℝ) ≤ 14.4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  push_cast at h1 h2
  rw [hs1] at h1
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

end CSLibExtTest.MachineLearning.BetterOfTwoRuns
