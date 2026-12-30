/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.SampledGradientMistakes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Tests for sampled policy gradient with one right answer

Two answers `true` (right) and `false` with equal logits `0`, so `J₀ = 1/2` and `x₀ = 1`.

* One attempt: `1/2` wrong answers on average.
* Two attempts: after a right answer the logits are `η/2` and `-η/2`, so the probability of a
  wrong answer is `1/(1 + e^η)`, and `W = (1/2)(1 + 1/2) + (1/2)/(1 + e^η) = 3/4 + 1/(2(1 + e^η))`.
* The three theorems with all hypotheses proved; the lower bound for two attempts is `3/4`.
-/

open Real

namespace Cslib.MachineLearning.VerifiableRewards.SampledGradientMistakes

-- The initial logits.
private def θ₀ : Bool → ℝ := fun _ ↦ 0

private theorem softmax_θ₀ (y : Bool) : softmax θ₀ y = 1 / 2 := by
  simp [softmax, θ₀]

-- One attempt: `1/2` wrong answers on average.
example (η : ℝ) : mistakes η true 1 θ₀ = 1 / 2 := by
  simp [mistakes, softmax_θ₀]

-- Two attempts: `3/4 + 1/(2(1 + e^η))` wrong answers on average.
example (η : ℝ) : mistakes η true 2 θ₀ = 3 / 4 + 1 / (2 * (1 + exp η)) := by
  have h1 : step η true true θ₀ = fun z ↦ if z = true then η / 2 else -(η / 2) := by
    funext z; cases z <;> simp [step, softmax_θ₀, θ₀] <;> ring
  have h2 : step η true false θ₀ = θ₀ := by funext z; simp [step]
  have h3 : softmax (fun z : Bool ↦ if z = true then η / 2 else -(η / 2)) false =
      1 / (1 + exp η) := by
    simp only [softmax, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have : exp η = exp (η / 2) * exp (η / 2) := by rw [← exp_add]; ring_nf
    rw [this, exp_neg]
    field_simp
    ring
  simp [mistakes, softmax_θ₀, h1, h2, h3]
  ring

-- One right answer with step `1`: the odds bounds.
example : odds true θ₀ * exp (1 * (1 - softmax θ₀ true)) ≤ odds true (step 1 true true θ₀) ∧
    odds true (step 1 true true θ₀) ≤ odds true θ₀ * exp (2 * 1 * (1 - softmax θ₀ true)) := by
  obtain ⟨-, h2, h3, -⟩ := odds_step (η := 1) (by norm_num) true θ₀
  exact ⟨h2, h3⟩

-- With `J₀ = 1/2`, for every step `η > 0`, the mistakes are at most
-- `1 / (1 - e^{-η/2}) + 1 + (2/η) log (1 + η T / 2)`.
example (η : ℝ) (hη : 0 < η) (T : ℕ) :
    mistakes η true T θ₀ ≤ 1 / (1 - exp (-(η / 2))) + 1 + 2 / η * log (1 + η * T / 2) := by
  have := (mistakes_le η true θ₀ T).2 hη
  rw [softmax_θ₀] at this
  norm_num at this ⊢
  exact this

-- For every step size, at least `3/4` wrong answers in two attempts.
example (η : ℝ) : 3 / 4 ≤ mistakes η true 2 θ₀ := by
  have := (mistakes_ge η true θ₀ 2).1
  rw [softmax_θ₀] at this
  norm_num at this
  exact this

end Cslib.MachineLearning.VerifiableRewards.SampledGradientMistakes
