/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SquareLossBall
import Mathlib.Tactic

/-!
# Tests for the exact price of the square loss on a ball

* No rounds: the least guaranteed regret is $0$.
* The line, two rounds: the least guaranteed regret is $5/4$, and the minimax forecaster has regret
  exactly $5/4$ against the points $1, -1$.
* Following the mean of the past points ($x_0 = 0$, $x_1 = y_0$) has regret $3$ against the points
  $1, -1$, larger than $V_2 = 5/4$.
* The value for three rounds: $V_3 = 1/3 + 4/9 + 52/81 = 115/81$, and $V_3 \le 1 + \log 3$.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.SquareLossBall

namespace CSLibExtTest.MachineLearning.SquareLossBall

-- No rounds: the least guaranteed regret is `0`.
example : IsLeast {c : ℝ | ∃ A : Strategy ℝ, ∀ y : Fin 0 → ℝ, (∀ t, ‖y t‖ ≤ 1) →
    regret A y ≤ c} 0 := by
  simpa [minimaxValue_facts.1] using isLeast_guaranteedRegret (e := (1 : ℝ)) (by simp) 0

-- The line, two rounds: the least guaranteed regret is `5/4`.
example : IsLeast {c : ℝ | ∃ A : Strategy ℝ, ∀ y : Fin 2 → ℝ, (∀ t, ‖y t‖ ≤ 1) →
    regret A y ≤ c} (5 / 4) := by
  simpa [minimaxValue_facts.2.2.1] using isLeast_guaranteedRegret (e := (1 : ℝ)) (by simp) 2

-- The minimax forecaster has regret exactly `5/4` against the points `1, -1`.
example : regret (minimaxStrategy 2) ![(1 : ℝ), -1] = 5 / 4 := by
  rw [regret_eq]
  simp [play, minimaxStrategy, coef, Fin.sum_univ_two]
  norm_num

-- Following the mean of the past points.
noncomputable def meanStrategy : Strategy ℝ := fun t h => (∑ i, h i) / t

-- Following the mean has regret `3` against the points `1, -1`.
example : regret meanStrategy ![(1 : ℝ), -1] = 3 := by
  rw [regret_eq]
  simp [play, meanStrategy, Fin.sum_univ_two]
  norm_num

-- `3` is larger than `V₂ = 5/4`.
example : minimaxValue 2 < 3 := by
  rw [minimaxValue_facts.2.2.1]
  norm_num

-- The value for three rounds.
example : minimaxValue 3 = 115 / 81 := by
  norm_num [minimaxValue, coef, Finset.sum_range_succ]

-- The value for three rounds is at most `1 + log 3`.
example : (115 : ℝ) / 81 ≤ 1 + Real.log 3 := by
  have h := minimaxValue_facts.2.2.2.2.2 3
  rwa [show minimaxValue 3 = 115 / 81 by norm_num [minimaxValue, coef, Finset.sum_range_succ],
    show ((3 : ℕ) : ℝ) = 3 by norm_num] at h

end CSLibExtTest.MachineLearning.SquareLossBall
