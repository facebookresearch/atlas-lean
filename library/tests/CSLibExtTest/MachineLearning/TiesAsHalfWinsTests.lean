/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.TiesAsHalfWins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Real Filter Topology
open Cslib.MachineLearning Cslib.MachineLearning.TiesAsHalfWins

namespace CSLibExtTest.MachineLearning.TiesAsHalfWins

/-! ## Equal scores -/

-- At `D = 0` the log-odds is `0`, for every `ν`.
example (ν : ℝ) : halfWinLogOdds ν 0 = 0 := by
  simp [halfWinLogOdds]

-- At `D = 0` the half-win rate is `1/2`, for every `ν ≥ 0`.
example (ν : ℝ) (hν : 0 ≤ ν) : davidsonHalfWin ν 0 = 1 / 2 := by
  rw [← halfWinLogOdds_davidson.1 ν 0 hν]
  simp [halfWinLogOdds, sigmoid_zero]

/-! ## Exact values at `D = 2 log 2` -/

-- At `D = 2 log 2` the log-odds is `log (2 + ν/2) - log (1/2 + ν/2)`.
theorem logOdds_two_log_two (ν : ℝ) :
    halfWinLogOdds ν (2 * log 2) = log (2 + ν / 2) - log (1 / 2 + ν / 2) := by
  have e1 : exp (2 * log 2 / 2) = 2 := by
    rw [show 2 * log 2 / 2 = log 2 by ring, exp_log two_pos]
  have e2 : exp (-(2 * log 2) / 2) = 1 / 2 := by
    rw [show -(2 * log 2) / 2 = -log 2 by ring, exp_neg, exp_log two_pos, one_div]
  rw [halfWinLogOdds, e1, e2]

-- `ν = 0`: the log-odds is `log 4`, the difference itself.
example : halfWinLogOdds 0 (2 * log 2) = log 4 := by
  rw [(halfWinLogOdds_davidson.2.2.2.1 _).1, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

-- `ν = 1`: the log-odds is `log (5/2)`, strictly between `log 2` and `log 4`.
example : halfWinLogOdds 1 (2 * log 2) = log (5 / 2) := by
  rw [logOdds_two_log_two, ← log_div (by norm_num) (by norm_num)]
  norm_num

-- `ν = 2`: the log-odds is `log 2`, half the difference.
example : halfWinLogOdds 2 (2 * log 2) = log 2 := by
  rw [(halfWinLogOdds_davidson.2.2.2.1 _).2]
  ring

-- `ν = 3`: the log-odds is `log (7/4)`, below `log 2`.
example : halfWinLogOdds 3 (2 * log 2) = log (7 / 4) := by
  rw [logOdds_two_log_two, ← log_div (by norm_num) (by norm_num)]
  norm_num

-- `ν = 1`: the half-win rate is `5/7`.
example : davidsonHalfWin 1 (2 * log 2) = 5 / 7 := by
  have e1 : exp (2 * log 2 / 2) = 2 := by
    rw [show 2 * log 2 / 2 = log 2 by ring, exp_log two_pos]
  have e2 : exp (-(2 * log 2) / 2) = 1 / 2 := by
    rw [show -(2 * log 2) / 2 = -log 2 by ring, exp_neg, exp_log two_pos, one_div]
  rw [davidsonHalfWin, e1, e2]
  norm_num

-- The bounds at `ν = 1` and `ν = 3`, from the theorem.
example : log 2 < halfWinLogOdds 1 (2 * log 2) ∧ halfWinLogOdds 1 (2 * log 2) < 2 * log 2 ∧
    halfWinLogOdds 3 (2 * log 2) < log 2 := by
  have hD : 0 < 2 * log 2 := by positivity
  have h1 := halfWinLogOdds_davidson.2.2.2.2.1 1 _ hD
  have h3 := halfWinLogOdds_davidson.2.2.2.2.1 3 _ hD
  refine ⟨?_, h1.2.1 one_pos, ?_⟩
  · have := h1.2.2.1 zero_le_one (by norm_num)
    linarith
  · have := h3.2.2.2 (by norm_num)
    linarith

/-! ## Three players with `ν = 1` -/

-- Scores `0`, `2 log 2` and `4 log 2` for three responses to a single prompt.
noncomputable def threeScores (p : Unit × Fin 3) : ℝ := 2 * (p.2 : ℕ) * log 2

-- No Bradley–Terry model fits their half-win rates with `ν = 1`.
example : ¬ FollowsBradleyTerry
    (fun x y₁ y₂ ↦ davidsonHalfWin 1 (threeScores (x, y₁) - threeScores (x, y₂))) := by
  have hl : 0 < log 2 := log_pos one_lt_two
  rw [(halfWinLogOdds_add_iff.2.1 1 threeScores zero_le_one
    ⟨(), 0, 1, 2, by norm_num [threeScores, hl.ne'], by norm_num [threeScores, hl.ne'],
      by norm_num [threeScores, hl.ne']⟩)]
  norm_num

-- Directly: two steps of `2 log 2` give `2 log (5/2) = log (25/4)`, one step of `4 log 2` gives
-- `log 6`.
example : halfWinLogOdds 1 (4 * log 2) = log 6 := by
  have e1 : exp (4 * log 2 / 2) = 4 := by
    rw [show 4 * log 2 / 2 = 2 * log 2 by ring, ← log_rpow two_pos, exp_log (by positivity)]
    norm_num
  have e2 : exp (-(4 * log 2) / 2) = 1 / 4 := by
    rw [show -(4 * log 2) / 2 = -(2 * log 2) by ring, exp_neg, ← log_rpow two_pos,
      exp_log (by positivity)]
    norm_num
  rw [halfWinLogOdds, e1, e2, ← log_div (by norm_num) (by norm_num)]
  norm_num

/-! ## Two scores: a fit for every `ν` -/

-- One prompt and two responses with scores `0` and `1`.
noncomputable def twoScores (p : Unit × Bool) : ℝ := if p.2 then 1 else 0

-- With two scores the half-win rates with `ν = 1` follow a Bradley–Terry model, so the condition
-- of three different scores cannot be dropped.
example : FollowsBradleyTerry
    (fun x y₁ y₂ ↦ davidsonHalfWin 1 (twoScores (x, y₁) - twoScores (x, y₂))) := by
  have hT := halfWinLogOdds_davidson
  refine ⟨fun p ↦ if p.2 then halfWinLogOdds 1 1 else 0,
    funext fun x ↦ funext fun y₁ ↦ funext fun y₂ ↦ ?_⟩
  rw [bradleyTerry_eq_sigmoid, ← hT.1 1 _ zero_le_one]
  congr 1
  cases y₁ <;> cases y₂ <;> simp [twoScores, halfWinLogOdds]

/-! ## `ν = 2`: half the scores -/

-- Half the scores fit the half-win rates with `ν = 2`, for the same three responses.
example : (fun x y₁ y₂ ↦ davidsonHalfWin 2 (threeScores (x, y₁) - threeScores (x, y₂))) =
    bradleyTerry (fun p ↦ threeScores p / 2) :=
  (halfWinLogOdds_add_iff.2.2 threeScores _).mpr ⟨fun _ ↦ 0, fun _ _ ↦ by ring⟩

/-! ## The threshold model at `η = 0` -/

-- With `η = 0` there are no ties and the half-win rate is the Bradley–Terry one.
example (D : ℝ) : sigmoid (D - 0) + (1 - sigmoid (D - 0) - sigmoid (-D - 0)) / 2 = sigmoid D := by
  rw [sub_zero, sub_zero, sigmoid_neg]
  ring

-- With `η = 0` and `D > 0` the log-odds equals `D`.
example (D : ℝ) (hD : 0 < D) : halfWinLogOdds (2 * cosh 0) (2 * D) = D :=
  ((raoKupper_halfWin 0 D).2 hD).2.2.mpr rfl

-- With `η = log 2` and `D > 0` it is strictly below `D`.
example (D : ℝ) (hD : 0 < D) : halfWinLogOdds (2 * cosh (log 2)) (2 * D) < D := by
  obtain ⟨-, hle, hiff⟩ := (raoKupper_halfWin (log 2) D).2 hD
  refine lt_of_le_of_ne hle fun h ↦ ?_
  have := hiff.mp h
  rw [log_eq_zero] at this
  norm_num at this

/-! ## The limit -/

-- At `ν = 2` the gap `L - D/2` tends to `log 1 = 0`.
example : Tendsto (fun D ↦ halfWinLogOdds 2 D - D / 2) atTop (𝓝 0) := by
  have := halfWinLogOdds_davidson.2.2.2.2.2 2 two_pos
  rwa [div_self two_ne_zero, log_one] at this

end CSLibExtTest.MachineLearning.TiesAsHalfWins
