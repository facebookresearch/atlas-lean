/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Decision.OldInformation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How old may information be: examples

* `α = 1/10`, `β = 1/5`, `u = w = 1` (so `π = 1/3`, `κ = 7/10`, `θ = 1/2`): after a `1` the
  probabilities of state `1` at ages `0, …, 4` are `1, 4/5, 33/50, 281/500, 2467/5000`; the value
  of the state `d` steps ago is positive for `d ≤ 3` and `0` for every `d ≥ 4`.
* `α = 1/4`, `β = 3/4` (so `κ = 0`), `u = w = 1`: the state one or more steps ago is worth `0`.
* `α = β = 1/10`, `u = w = 1` (so `π = θ = 1/2`, `κ = 4/5`): the value of the state `d` steps ago
  is `(4/5)^d / 2`, positive for every `d`.
* `α = 9/10`, `β = 4/5`, `u = w = 1` (so `κ = -7/10 < 0`): the value never increases with `d`; at
  ages `1` and `2` it is `27/85` and `92/425`.
-/

namespace MathlibExtTest.OldInformation

open MathlibExt.Probability.Decision.OldInformation

-- The constants of the first example: `π = 1/3`, `κ = 7/10`, `θ = 1/2`.
private theorem constants :
    (1 / 10 : ℝ) / (1 / 10 + 1 / 5) = 1 / 3 ∧ (1 : ℝ) - 1 / 10 - 1 / 5 = 7 / 10 ∧
      (1 : ℝ) / (1 + 1) = 1 / 2 := by
  norm_num

-- The probabilities of state `1` after a `1`, at ages `0` to `4`.
example : (transitionMatrix (1 / 10) (1 / 5) ^ 0) 1 1 = 1 ∧
    (transitionMatrix (1 / 10) (1 / 5) ^ 1) 1 1 = 4 / 5 ∧
    (transitionMatrix (1 / 10) (1 / 5) ^ 2) 1 1 = 33 / 50 ∧
    (transitionMatrix (1 / 10) (1 / 5) ^ 3) 1 1 = 281 / 500 ∧
    (transitionMatrix (1 / 10) (1 / 5) ^ 4) 1 1 = 2467 / 5000 := by
  obtain ⟨c1, c2, -⟩ := constants
  have h : ∀ d, (transitionMatrix (1 / 10) (1 / 5) ^ d) 1 1 = 1 / 3 + (7 / 10) ^ d * (2 / 3) := by
    intro d
    have := (transitionMatrix_pow (α := 1 / 10) (β := 1 / 5) (by norm_num) d).1
    rw [this, c1, c2]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [h] <;> norm_num

-- The state `d` steps ago is worth something for `d ≤ 3` and nothing for `d ≥ 4`.
example : (∀ d ≤ 3, 0 < oldInfoValue (1 / 10) (1 / 5) 1 1 d) ∧
    ∀ d ≥ 4, oldInfoValue (1 / 10) (1 / 5) 1 1 d = 0 := by
  obtain ⟨c1, c2, c3⟩ := constants
  have hpos : ∀ d, (0 < oldInfoValue (1 / 10) (1 / 5) 1 1 d ↔ 1 / 4 < (7 / 10 : ℝ) ^ d) := by
    intro d
    have h := (oldInfoValue_pos_iff (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 1 + 1) d).2.2.1
    simp only [c1, c2, c3] at h
    rw [h (by norm_num) (by norm_num)]
    constructor
    · intro hd; linarith
    · intro hd; linarith
  have hnn : ∀ d, 0 ≤ oldInfoValue (1 / 10) (1 / 5) 1 1 d := fun d ↦
    (oldInfoValue_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) d).2.1
  refine ⟨fun d hd ↦ (hpos d).2 ?_, fun d hd ↦ ?_⟩
  · interval_cases d <;> norm_num
  · refine le_antisymm (not_lt.1 fun h ↦ ?_) (hnn d)
    have h1 := (hpos d).1 h
    have h2 : (7 / 10 : ℝ) ^ d ≤ (7 / 10) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    norm_num at h2
    linarith

-- With `κ = 0` the state one or more steps ago is worth nothing.
example (d : ℕ) (hd : 1 ≤ d) : oldInfoValue (1 / 4) (3 / 4) 1 1 d = 0 := by
  have h := (oldInfoValue_pos_iff (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (0 : ℝ) < 1 + 1) d).1
  rw [show (1 : ℝ) - 1 / 4 - 3 / 4 = 0 by norm_num, show (1 / 4 : ℝ) / (1 / 4 + 3 / 4) = 1 / 4 by
    norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, abs_zero, zero_pow (by omega)] at h
  exact h (by norm_num)

-- When the decision without information is a tie, the value is `(4/5)^d / 2`.
example (d : ℕ) : oldInfoValue (1 / 10) (1 / 10) 1 1 d = (4 / 5) ^ d / 2 := by
  have h := (oldInfoValue_pos_iff (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 + 1) d).2.2.2.2
  rw [show (1 : ℝ) - 1 / 10 - 1 / 10 = 4 / 5 by norm_num, show (1 / 10 : ℝ) / (1 / 10 + 1 / 10) =
    1 / 2 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h
  rw [h rfl]
  ring

-- With `κ = -7/10 < 0` the value never increases with the age; at ages `1` and `2` it is `27/85`
-- and `92/425`.
example : (1 : ℝ) - 9 / 10 - 4 / 5 < 0 ∧ Antitone (oldInfoValue (9 / 10) (4 / 5) 1 1) ∧
    oldInfoValue (9 / 10) (4 / 5) 1 1 1 = 27 / 85 ∧
    oldInfoValue (9 / 10) (4 / 5) 1 1 2 = 92 / 425 := by
  have h := fun d ↦ oldInfoValue_eq (α := 9 / 10) (β := 4 / 5) (u := 1) (w := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) d
  refine ⟨by norm_num, (h 0).2.2 (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [(h 1).1]; norm_num [max_def]
  · rw [(h 2).1]; norm_num [max_def]

end MathlibExtTest.OldInformation
