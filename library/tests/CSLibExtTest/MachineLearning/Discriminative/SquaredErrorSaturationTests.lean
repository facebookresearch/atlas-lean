/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Discriminative.SquaredErrorSaturation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the squared error against the cross-entropy of a logistic output

* At $\sigma(z) = 1/100$ the factor $2\sigma(z)(1 - \sigma(z))$ is $99/5000$, less than $1/50$.
* With the step $1/10$, gradient descent on the squared error from the score $-10$ reaches a score
  at least $-9$ only after at least $40000$ steps, from $e > 2.7182818283$.
* With the step $1/10$, gradient descent on the cross-entropy from the score $-10$ reaches a score
  at least $-9$ within $11$ steps.

The second example assumes a number of steps $k$ after which the score is at least $-9$; the others
have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.SquaredErrorSaturation

open Real Cslib.MachineLearning.LogisticRegression Cslib.MachineLearning.SquaredErrorSaturation

example : 2 * (1 / 100 : ℝ) * (1 - 1 / 100) = 99 / 5000 ∧ (99 / 5000 : ℝ) < 1 / 50 := by
  norm_num

-- `e^9 > 8000`.
private theorem exp_nine : 8000 < exp 9 := by
  have h := exp_one_gt_d9
  have h9 : exp 9 = exp 1 ^ 9 := by rw [← exp_nat_mul]; norm_num
  rw [h9]
  calc (8000 : ℝ) < 2.7182818283 ^ 9 := by norm_num
    _ < exp 1 ^ 9 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)

example (k : ℕ)
    (hk : -9 ≤ (fun z => z - 1 / 10 * (2 * sigmoid z * (1 - sigmoid z) * (sigmoid z - 1)))^[k]
      (-10)) : 40000 ≤ k := by
  have h := squaredError_steps (η := 1 / 10) (a := -10) (b := -9) (by norm_num) le_rfl k hk
  have he := exp_nine
  norm_num at h
  have : (40000 : ℝ) ≤ k := by linarith
  exact_mod_cast this

example : ∃ k ≤ 11,
    -9 ≤ (fun z => z - 1 / 10 * (sigmoid z - ind true))^[k] (-10) := by
  obtain ⟨k, hk, h⟩ := crossEntropy_steps (η := 1 / 10) (b := -9) (by norm_num) (-10)
  refine ⟨k, hk.trans ?_, h⟩
  rw [Nat.ceil_le]
  have he : exp (-9) ≤ 1 / 10 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos 9) (by norm_num)]
    linarith [exp_nine]
  push_cast
  linarith

end CSLibExtTest.MachineLearning.SquaredErrorSaturation
