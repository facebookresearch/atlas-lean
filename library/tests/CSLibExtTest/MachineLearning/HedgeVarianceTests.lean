/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.HedgeVariance

/-!
# Tests for the variance form of the Hedge regret bound

* Two experts, one round with losses `1` and `0`, `η = 1`: the regret against the second expert,
  `1/2`, is at most `log 2 + 1/4`.
* Two experts with the common loss `1/2` in one round: the summed variance is `0` while the
  summed second moment is `1/4`, so the variance bound is strictly smaller.
-/

namespace CSLibExtTest.MachineLearning.HedgeVariance

open Cslib.MachineLearning.Hedge Real

/-- The losses `1` for expert `0` and `0` for expert `1`. -/
def oneZero : Fin 2 → ℝ := ![1, 0]

theorem bounded_oneZero : Bounded [oneZero] := by
  intro ℓ hℓ i
  simp only [List.mem_singleton] at hℓ
  subst hℓ
  fin_cases i <;> simp [oneZero]

example : algLoss 1 [oneZero] (fun _ => 1) ≤
    expertLoss 1 [oneZero] + log 2 / 1 + 1 * algVar 1 [oneZero] (fun _ => 1) := by
  have h := algLoss_le_var one_pos le_rfl [oneZero] bounded_oneZero 1
  simpa using h

example : algLoss 1 [oneZero] (fun _ => 1) = 1 / 2 ∧ algVar 1 [oneZero] (fun _ => 1) = 1 / 4 := by
  constructor
  · simp [algLoss, roundLoss, total, oneZero, Fin.sum_univ_two]
  · simp [algVar, roundLoss, total, oneZero, Fin.sum_univ_two]
    norm_num

/-- The common loss `1/2` for both experts. -/
noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

example (η : ℝ) : algVar η [half] (fun _ => 1) = 0 ∧ algSq η [half] (fun _ => 1) = 1 / 4 := by
  constructor
  · simp [algVar, roundLoss, total, half]
  · simp [algSq, roundSq, total, half]
    norm_num

end CSLibExtTest.MachineLearning.HedgeVariance
