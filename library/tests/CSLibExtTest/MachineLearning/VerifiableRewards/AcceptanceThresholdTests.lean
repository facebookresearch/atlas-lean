/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.AcceptanceThreshold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the acceptance threshold

* An exact run: with step `1/2`, target `1/4`, initial threshold `1/2`, and every answer wrong
  with score `1`, the thresholds are `1/2`, `7/8`, `5/4`, `9/8`, and two wrong answers are accepted
  in the first three rounds.
* Alternating wrong answers with score `1` and right answers with score `0`: every hypothesis of
  both theorems is proved; the rate of accepted wrong answers obeys the bound, and
  no right answer is ever accepted.
* The floor: with step `1/2`, target `1/2` and initial threshold `1/8`, a right answer brings the
  threshold to `0`.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.AcceptanceThresholdTests

open Finset Cslib.MachineLearning.VerifiableRewards.AcceptanceThreshold

/-! ### An exact run -/

example : threshold (1 / 2) (1 / 4) (1 / 2) (fun _ => 1) (fun _ => true) 1 = 7 / 8 := by
  norm_num [threshold]

example : threshold (1 / 2) (1 / 4) (1 / 2) (fun _ => 1) (fun _ => true) 2 = 5 / 4 := by
  norm_num [threshold]

example : threshold (1 / 2) (1 / 4) (1 / 2) (fun _ => 1) (fun _ => true) 3 = 9 / 8 := by
  norm_num [threshold]

example : ∑ t ∈ range 3, acceptedWrong (1 / 2) (1 / 4) (1 / 2) (fun _ => 1) (fun _ => true) t =
    2 := by
  norm_num [sum_range_succ, acceptedWrong, threshold]

example : threshold (1 / 2) (1 / 2) (1 / 8) (fun _ => 1) (fun _ => false) 1 = 0 := by
  norm_num [threshold]

/-! ### A judge that gives higher scores to wrong answers -/

-- The answers of the even rounds are wrong, those of the odd rounds are right.
private def wrong (t : ℕ) : Bool := decide (t % 2 = 0)

-- The judge gives the score `1` to a wrong answer and `0` to a right one.
private def score (t : ℕ) : ℝ := if wrong t then 1 else 0

example (T : ℕ) (hT : 1 ≤ T) :
    (∑ t ∈ range T, acceptedWrong (1 / 2) (1 / 4) (1 / 2) score wrong t) / T ≤
      1 / 4 + (1 + 1 / 2) / (1 / 2 * T) ∧
    ∀ t, ¬(threshold (1 / 2) (1 / 4) (1 / 2) score wrong t < score t ∧ wrong t = false) := by
  have hs : ∀ t, score t ≤ 1 := fun t => by unfold score; split_ifs <;> norm_num
  refine ⟨(acceptance_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) score hs
    wrong).2.2 (by norm_num) T hT, no_right_answer_accepted (by norm_num) score wrong ?_⟩
  intro t ht
  simp [score, ht]

end Cslib.MachineLearning.VerifiableRewards.AcceptanceThresholdTests
