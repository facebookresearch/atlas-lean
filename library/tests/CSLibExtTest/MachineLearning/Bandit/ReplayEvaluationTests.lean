/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ReplayEvaluation
import Mathlib.Tactic

/-!
# Tests for the replay of uniformly logged events

* With $2$ arms and $2$ logged events, both events are kept with probability $1/4$, one with
  probability $1/2$ and none with probability $1/4$.
* With a single arm every logged event is kept.

The examples hold for every law of contexts and rewards and every policy.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ReplayEvaluation

open scoped ENNReal

open Cslib.MachineLearning.Bandit.ReplayEvaluation

variable {Ω X R : Type*}

/-- With $2$ arms and $2$ logged events, both events are kept with probability $1/4$, one with
probability $1/2$ and none with probability $1/4$. -/
example (D : PMF Ω) (x : Ω → X) (r : Ω → Bool → R) (π : List (X × Bool × R) → X → PMF Bool) :
    (replay D x r π 2 []).map List.length 2 = 1 / 4 ∧
      (replay D x r π 2 []).map List.length 1 = 1 / 2 ∧
      (replay D x r π 2 []).map List.length 0 = 1 / 4 := by
  simp only [(map_length_replay_apply D x r π 2 _).1, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.one_sub_inv_two]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Nat.choose, ← ENNReal.inv_pow]
  · norm_num [Nat.choose]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  · norm_num [Nat.choose, ← ENNReal.inv_pow]

/-- With a single arm every logged event is kept. -/
example (D : PMF Ω) (x : Ω → X) (r : Ω → Unit → R) (π : List (X × Unit × R) → X → PMF Unit)
    (n : ℕ) : (replay D x r π n []).map List.length n = 1 := by
  simp [(map_length_replay_apply D x r π n n).1]

end CSLibExtTest.MachineLearning.Bandit.ReplayEvaluation
