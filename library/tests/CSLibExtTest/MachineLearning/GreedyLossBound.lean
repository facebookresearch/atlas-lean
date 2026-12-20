/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GreedyLossBound
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.MachineLearning.GreedyLossBound`

* Greedy plays the first action in the first round, where no loss has been seen.
* After a round in which the first of two actions lost `1` and the second `0`, Greedy plays the
  second action.
* After a round in which both of two actions lost `1`, Greedy plays the first action, the least
  index.
* On two actions with losses `0` or `1`, the loss of Greedy over `T` rounds is at most twice the
  least total loss of a single action plus `1`.
-/

namespace CSLibExtTest.MachineLearning.GreedyLossBound

open Finset MathlibExt.GameTheory.Regret Cslib.MachineLearning.OnlineExperts

-- In the first round Greedy plays the first action.
example (N : ℕ) [NeZero N] (h : Fin 0 → Fin N → Set.Icc (0 : ℝ) 1) : greedy 0 h = 0 :=
  le_antisymm (greedy_le_of_le 0 h fun j => by simp) (Fin.zero_le _)

/-- The losses `1` for the first action and `0` for the second, in one round. -/
noncomputable def firstLoses : Fin 1 → Fin 2 → Set.Icc (0 : ℝ) 1 :=
  fun _ i => if i = 0 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

-- After it, Greedy plays the second action.
example : greedy 1 firstLoses = 1 := by
  have h := greedy_le 1 firstLoses 1
  by_contra hne
  have h0 : greedy 1 firstLoses = 0 := by omega
  rw [h0] at h
  norm_num [firstLoses] at h

/-- The losses `1` for both of two actions, in one round. -/
noncomputable def bothLose : Fin 1 → Fin 2 → Set.Icc (0 : ℝ) 1 :=
  fun _ _ => ⟨1, by norm_num⟩

-- After it, Greedy plays the first action, the least index.
example : greedy 1 bothLose = 0 :=
  le_antisymm (greedy_le_of_le 1 bothLose fun j => by simp [bothLose]) (Fin.zero_le _)

-- On two actions, the loss of Greedy is at most twice the least loss plus `1`.
example (loss : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1)
    (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (T : ℕ) :
    expectedLoss (fun (t : Fin T) i => (decision (ofDeterministic greedy) loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) ≤ 2 * bestLoss loss T + 1 := by
  have h := expectedLoss_greedy_le loss hloss T
  norm_num at h
  linarith

end CSLibExtTest.MachineLearning.GreedyLossBound
