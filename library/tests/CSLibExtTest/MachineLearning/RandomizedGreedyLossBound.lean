/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RandomizedGreedyLossBound
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.MachineLearning.RandomizedGreedyLossBound`

* In the first round, where no loss has been seen, Randomized Greedy puts probability `1/2` on
  each of two actions.
* With one action, `ln 1 = 0`, and the expected loss of Randomized Greedy is at most the least
  total loss.
* On two actions with losses `0` or `1`, the expected loss is at most `ln 2 + (1 + ln 2) L_min`.
-/

namespace CSLibExtTest.MachineLearning.RandomizedGreedyLossBound

open Finset MathlibExt.GameTheory.Regret Cslib.MachineLearning.OnlineExperts

-- In the first round every action is a leader.
theorem leaders_zero {X : Type*} [Fintype X] [Nonempty X] (loss : ℕ → X → Set.Icc (0 : ℝ) 1) :
    leaders loss 0 = Set.univ := by
  have h : ∀ j, cumulativeLoss (fun (s : Fin 0) a => (loss s.val a : ℝ)) j = 0 := fun j => by
    simp [cumulativeLoss]
  ext i
  simp only [leaders, bestLoss, Set.mem_ofPred_eq, Set.mem_univ, iff_true, h]
  exact (inf'_const univ_nonempty 0).symm

-- So Randomized Greedy puts probability `1/2` on each of two actions.
example (loss : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    (decision randomizedGreedy loss 0).weights i = 1 / 2 := by
  classical
  rw [decision_randomizedGreedy_weights, leaders_zero]
  simp

-- With one action, the expected loss is at most the least total loss.
example (loss : ℕ → Unit → Set.Icc (0 : ℝ) 1)
    (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (T : ℕ) :
    expectedLoss (fun (t : Fin T) i => (decision randomizedGreedy loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) ≤ bestLoss loss T := by
  have h := expectedLoss_randomizedGreedy_le loss hloss T
  simpa using h

-- On two actions, the bound with `ln 2`.
example (loss : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1)
    (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (T : ℕ) :
    expectedLoss (fun (t : Fin T) i => (decision randomizedGreedy loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) ≤ Real.log 2 + (1 + Real.log 2) * bestLoss loss T := by
  have h := expectedLoss_randomizedGreedy_le loss hloss T
  simpa using h

end CSLibExtTest.MachineLearning.RandomizedGreedyLossBound
