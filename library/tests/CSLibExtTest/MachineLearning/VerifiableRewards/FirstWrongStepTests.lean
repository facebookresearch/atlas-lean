/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.FirstWrongStep
import Mathlib.Tactic

/-!
# Tests for finding the first wrong step

* `clog_values`: `⌈log₂ 2⌉ = 1`, `⌈log₂ 4⌉ = 2` and `⌈log₂ 5⌉ = 3`.
* `one_call`, `two_calls`, `three_calls`: bisection finds the first wrong step of a solution
  of `1`, `3` and `4` steps with `1`, `2` and `3` calls, for every number of right steps.
* `run_four_two`: for `4` steps of which the first `2` are right, the answers are yes, no, yes
  (questions `2`, `3`, `2`), and the guess is `2`.
* `no_one_call`, `no_two_calls`: no strategy with `1` call is right for every solution of
  `3` steps, and no strategy with `2` calls for every solution of `4` steps.
-/

open Cslib.MachineLearning.VerifiableRewards.FirstWrongStep

namespace CSLibExtTest.MachineLearning.VerifiableRewards.FirstWrongStep

theorem clog_values : Nat.clog 2 2 = 1 ∧ Nat.clog 2 4 = 2 ∧ Nat.clog 2 5 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)) ?_ <;>
    by_contra h <;>
    have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).mp
      (Nat.le_of_lt_succ (Nat.lt_of_not_ge h)) <;>
    norm_num at this

theorem one_call : ∀ v, v ≤ 1 → (bisection 1).guess (answers (bisection 1) (truth v) 1) = v := by
  have h := (first_wrong_step_calls 1).1
  rwa [show (1 : ℕ) + 1 = 2 from rfl, clog_values.1] at h

theorem two_calls : ∀ v, v ≤ 3 → (bisection 3).guess (answers (bisection 3) (truth v) 2) = v := by
  have h := (first_wrong_step_calls 3).1
  rwa [show (3 : ℕ) + 1 = 4 from rfl, clog_values.2.1] at h

theorem three_calls :
    ∀ v, v ≤ 4 → (bisection 4).guess (answers (bisection 4) (truth v) 3) = v := by
  have h := (first_wrong_step_calls 4).1
  rwa [show (4 : ℕ) + 1 = 5 from rfl, clog_values.2.2] at h

theorem run_four_two :
    answers (bisection 4) (truth 2) 3 = [true, false, true] ∧
      (bisection 4).guess (answers (bisection 4) (truth 2) 3) = 2 := by
  decide

theorem no_one_call (S : Strategy) : ¬ ∀ v, v ≤ 3 → S.guess (answers S (truth v) 1) = v := by
  intro h
  have := ((first_wrong_step_calls 3).2 S 1 h).1
  norm_num at this

theorem no_two_calls (S : Strategy) : ¬ ∀ v, v ≤ 4 → S.guess (answers S (truth v) 2) = v := by
  intro h
  have := ((first_wrong_step_calls 4).2 S 2 h).1
  norm_num at this

end CSLibExtTest.MachineLearning.VerifiableRewards.FirstWrongStep
