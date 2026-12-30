/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.RetryUntilAccepted
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for retrying until a noisy verifier accepts

* `p = α = β = 1/10`: with one check, the returned answer is right with probability `1/2` times
  the probability that an answer is returned, whatever the number of attempts; with two checks
  `c₂ = 9/10`, with three checks `c₃ = 81/82`.
* A verifier that never accepts a wrong answer (`α = 0`), with `p > 0` and `β < 1`: `c_m = 1` for
  every number `m ≥ 1` of checks.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.RetryUntilAcceptedTests

open Cslib.MachineLearning.VerifiableRewards.RetryUntilAccepted

-- One check, `p = α = β = 1/10`: `c₁ = 1/2`, whatever the number of attempts.
example (N : ℕ) :
    trialsProb (1 / 10) (1 / 10) (1 / 10) 1 N (returnedRight N) =
      1 / 2 * trialsProb (1 / 10) (1 / 10) (1 / 10) 1 N (returned N) := by
  rw [(retry_until_accepted (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 N).2.2.1]
  norm_num [rightGivenPass, passProb]

-- Two and three checks: `c₂ = 9/10` and `c₃ = 81/82`.
example : rightGivenPass (1 / 10) (1 / 10) (1 / 10) 2 = 9 / 10 ∧
    rightGivenPass (1 / 10) (1 / 10) (1 / 10) 3 = 81 / 82 := by
  constructor <;> norm_num [rightGivenPass, passProb]

-- `α = 0`, with `p > 0` and `β < 1`: `c_m = 1` for every `m ≥ 1`.
example {p β : ℝ} (hp : 0 < p) (hβ : β < 1) (m : ℕ) : rightGivenPass p 0 β (m + 1) = 1 := by
  have : 0 < p * (1 - β) ^ (m + 1) := mul_pos hp (pow_pos (by linarith) _)
  simp only [rightGivenPass, passProb, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, mul_zero, add_zero]
  exact div_self this.ne'

end Cslib.MachineLearning.VerifiableRewards.RetryUntilAcceptedTests
