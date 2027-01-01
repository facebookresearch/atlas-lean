/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ReturnFromCollapse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the return from a collapsed policy

* A difference of logits `0` is a fixed point of both steps.
* Equal logits: the gradient of the relative entropy from the uniform law vanishes, and with two
  answers the entropy bonus is `α log 2`.
* `η = 1/10`, `α = 1`, `θ₀ = 5`: the entropy bonus needs at least `54` steps to lower the difference
  of logits to at most `4`, and minus the relative entropy from the uniform law brings it to at most
  `1` within `88` steps.
* With the same values the difference stays nonnegative and reaches `[0, 1]` under the second bonus.
  With `ηα = 2` and `θ₀ = 3`, both steps keep the difference nonnegative.
* A negative start `θ₀ = -3`: the relative entropy from the uniform law needs no step.

Every hypothesis of the statements is proved.
-/

open Real Cslib.MachineLearning.ReturnFromCollapse

namespace CSLibExtTest.MachineLearning.ReturnFromCollapse

/-- **The difference `0` is fixed.** Both steps leave a difference of logits `0` unchanged. -/
theorem zero_fixed (η α : ℝ) (t : ℕ) :
    (entropyStep η α)^[t] 0 = 0 ∧ (klStep η α)^[t] 0 = 0 := by
  have h1 : entropyStep η α 0 = 0 := by simp [entropyStep]
  have h2 : klStep η α 0 = 0 := by simp [klStep, sigmoid_zero]
  exact ⟨Function.iterate_fixed h1 t, Function.iterate_fixed h2 t⟩

/-- **Equal logits.** At equal logits on three answers the gradient of the relative entropy from
the uniform law vanishes. -/
theorem klGradient_uniform (α : ℝ) (a : Fin 3) : klGradient α (0 : Fin 3 → ℝ) a = 0 := by
  simp [klGradient, softmax]

/-- **The entropy bonus at equal logits.** With two answers and equal logits, the entropy bonus
is `α log 2`. -/
theorem objective_uniform (α : ℝ) :
    Cslib.MachineLearning.SoftmaxBandit.objective α 0 (0 : Fin 2 → ℝ) = α * log 2 := by
  rw [(two_answers 0 α 0).2.1]
  simp [sigmoid_zero]

/-- `e^4 ≥ 54`. -/
theorem exp_four_ge : (54 : ℝ) ≤ exp 4 := by
  have h := exp_one_gt_d9
  have h4 : exp 4 = exp 1 ^ 4 := by
    rw [← exp_nat_mul]
    norm_num
  rw [h4]
  have h0 : (2.7182818283 : ℝ) ^ 4 ≤ exp 1 ^ 4 := by
    gcongr
  norm_num at h0 ⊢
  linarith

/-- **The entropy bonus is slow.** With `η = 1/10`, `α = 1` and `θ₀ = 5`, lowering the difference
of logits to `4` takes at least `54` steps. -/
theorem entropy_slow_example (t : ℕ) (ht : (entropyStep (1 / 10) 1)^[t] 5 ≤ 5 - 1) :
    (54 : ℝ) ≤ t := by
  have h := ((entropy_slow (η := 1 / 10) (α := 1) (by norm_num) one_pos).2.1 5 (by norm_num)
    t ht).1
  have he : exp (5 - 1) / (2 * (1 / 10) * 1 * 5) = exp 4 := by norm_num
  rw [he] at h
  linarith [exp_four_ge]

/-- `σ(1) ≥ 8/11`. -/
theorem sigmoid_one_ge : (8 / 11 : ℝ) ≤ sigmoid 1 := by
  have he : (8 / 3 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hinv : exp (-1) ≤ 3 / 8 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
    norm_num
    linarith
  rw [sigmoid_def, le_inv_comm₀ (by norm_num) (by positivity)]
  norm_num
  linarith

/-- **The relative entropy from the uniform law is fast.** With `η = 1/10`, `α = 1` and
`θ₀ = 5`, the difference of logits is at most `1` after at most `88` steps. -/
theorem kl_fast_example : ∃ t : ℕ, t ≤ 88 ∧ (klStep (1 / 10) 1)^[t] 5 ≤ 1 := by
  obtain ⟨t, ht, h⟩ := (kl_fast (η := 1 / 10) (α := 1) (by norm_num) one_pos).2.1 5
  refine ⟨t, ht.trans (Nat.ceil_le.2 ?_), h⟩
  have hs := sigmoid_one_ge
  rw [div_le_iff₀ (by nlinarith)]
  push_cast
  nlinarith

/-- **The relative entropy from the uniform law ends in `[0, 1]`.** With `η = 1/10`, `α = 1` and
`θ₀ = 5`, the difference of logits stays nonnegative and is in `[0, 1]` after at most `88`
steps. -/
theorem kl_fast_nonneg_example : ∃ t : ℕ, t ≤ 88 ∧ 0 ≤ (klStep (1 / 10) 1)^[t] 5 ∧
    (klStep (1 / 10) 1)^[t] 5 ≤ 1 := by
  obtain ⟨-, t, ht, h0, h1⟩ := (kl_fast (η := 1 / 10) (α := 1) (by norm_num) one_pos).2.2
    (by norm_num) 5 (by norm_num)
  refine ⟨t, ht.trans (Nat.ceil_le.2 ?_), h0, h1⟩
  have hs := sigmoid_one_ge
  rw [div_le_iff₀ (by nlinarith)]
  push_cast
  nlinarith

/-- **The boundary case `ηα = 2`.** From `θ₀ = 3`, both steps keep the difference of logits
nonnegative. -/
theorem largest_step (t : ℕ) :
    0 ≤ (entropyStep 2 1)^[t] 3 ∧ 0 ≤ (klStep 2 1)^[t] 3 :=
  ⟨(entropy_slow (η := 2) (α := 1) (by norm_num) one_pos).2.2 (by norm_num) 3 (by norm_num) t,
    ((kl_fast (η := 2) (α := 1) (by norm_num) one_pos).2.2 (by norm_num) 3 (by norm_num)).1 t⟩

/-- **A negative start.** From `θ₀ = -3` the relative entropy from the uniform law needs no step:
the bound on the number of steps is `0`. -/
theorem kl_negative_start (η α : ℝ) (hη : 0 < η) (hα : 0 < α) :
    ⌈(-3 - 1) / (2 * η * α * (sigmoid 1 - 1 / 2))⌉₊ = 0 := by
  have hs : 1 / 2 < sigmoid 1 := by
    have := sigmoid_lt (show (0 : ℝ) < 1 from one_pos)
    rwa [sigmoid_zero, ← one_div] at this
  refine Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) ?_)
  have : 0 < sigmoid 1 - 1 / 2 := by linarith
  positivity

end CSLibExtTest.MachineLearning.ReturnFromCollapse
