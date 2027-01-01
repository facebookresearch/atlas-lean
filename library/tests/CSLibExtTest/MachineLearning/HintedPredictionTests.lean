/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HintedPrediction
import Mathlib.Tactic

/-!
# Tests for the exact value of a hint

* Hints right with probability $3/4$: the regret of the equalizing forecaster is $5/16$ on every
  sequence of three outcomes, no deterministic forecaster guarantees less, and for every number of
  rounds the value is at most $3/8$.
* A hint that is right with probability $1$: the equalizing forecaster has regret $0$ on the
  outcomes $1, 0, 1$.
* A hint that is right with probability $1/2$: the values $1/2$ and $3/4$ for two and three rounds.
* No rounds: every forecaster has regret $0$.
* Following the hint in every round, with hints right with probability $3/4$, has regret $3/4$ on
  the outcomes $1, 1, 1$.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.HintedPrediction

namespace CSLibExtTest.MachineLearning.HintedPrediction

-- Hints right with probability `3/4`: the equalizing forecaster has regret `5/16` on every
-- sequence.
example (y : Fin 3 → Bool) : regret (3 / 4) (hintForecaster (3 / 4) 3) y = 5 / 16 := by
  rw [(regret_hintForecaster (by norm_num) (by norm_num) 3).2 y, hintValue_facts.2.2.1.2.2.1]

-- No deterministic forecaster guarantees less than `5/16` in three rounds.
example : IsLeast {c : ℝ | ∃ A : Forecaster, ∀ y : Fin 3 → Bool, regret (3 / 4) A y ≤ c}
    (5 / 16) := by
  have h := isLeast_guaranteedRegret (p := 3 / 4) (by norm_num) (by norm_num) 3
  rwa [hintValue_facts.2.2.1.2.2.1] at h

-- For every number of rounds the value is at most `3/8`.
example (T : ℕ) : hintValue (3 / 4) T ≤ 3 / 8 := by
  have h := hintValue_facts.1 (3 / 4) (by norm_num) (by norm_num) T
  norm_num at h
  linarith

-- A hint that is right with probability `1`: the equalizing forecaster has regret `0` on
-- the outcomes `1, 0, 1`.
example : regret 1 (hintForecaster 1 3) ![true, false, true] = 0 := by
  rw [(regret_hintForecaster (by norm_num) (by norm_num) 3).2, hintValue_facts.2.2.2.2]

-- A hint that is right with probability `1/2`: the values for two and three rounds.
example : hintValue (1 / 2) 2 = 1 / 2 ∧ hintValue (1 / 2) 3 = 3 / 4 :=
  ⟨hintValue_facts.2.2.2.1.2.1, hintValue_facts.2.2.2.1.2.2.1⟩

-- No rounds: every forecaster has regret `0`.
example (p : ℝ) (A : Forecaster) (y : Fin 0 → Bool) : regret p A y = 0 := by
  simp [regret]

-- Following the hint in every round.
def followHint : Forecaster := fun _ _ hint => (hint.toNat : ℝ)

-- With hints right with probability `3/4`, following the hint costs `3/4` on `1, 1, 1`.
example : regret (3 / 4) followHint ![true, true, true] = 3 / 4 := by
  have h0 : (Finset.univ.filter fun x : Fin 3 => ![true, true, true] x = false).card = 0 := by
    decide
  simp [regret, followHint, roundLoss, Fin.sum_univ_three, h0]
  norm_num

end CSLibExtTest.MachineLearning.HintedPrediction
