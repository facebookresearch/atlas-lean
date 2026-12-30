/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.StepRewards
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for rewards for the whole answer or for each step

* Two steps at `θ = 0`: `q = 1/2` and `P = 1/4`; the outcome gradient of a step is `1/8`, the step
  gradient is `1/4`, so one step of size `η = 1` moves each parameter by `1/8` with the outcome
  reward and by `1/4` with step rewards.
* `L = 4` steps, each right with probability `1/10` at the start, and `η = 1`, for runs built by
  recursion: with the outcome reward the answer is right with probability at least `1/2` only after
  at least `2500` iterations; with step rewards every step is right with probability more than `1/2`
  after `50` iterations, and the answer with probability at least `1/2` after `82` iterations.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.StepRewards

open Finset Real Cslib.MachineLearning.VerifiableRewards

/-- Two steps at `θ = 0`: the outcome gradient of the first step is `1/8`. -/
example : HasDerivAt (fun t ↦ ∏ i, sigmoid (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 t i))
    (1 / 8) 0 := by
  have h := (stepRewards_gradients (fun _ : Fin 2 ↦ (0 : ℝ)) 0).1
  convert h using 1
  simp [sigmoid_zero]
  norm_num

/-- Two steps at `θ = 0`: the step gradient of the first step is `1/4`, twice the outcome
gradient, the factor being the probability `1/2` that the other step is right. -/
example : HasDerivAt (fun t ↦ ∑ i, sigmoid (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 t i))
    (1 / 4) 0 := by
  have h := (stepRewards_gradients (fun _ : Fin 2 ↦ (0 : ℝ)) 0).2.1
  convert h using 1
  simp [sigmoid_zero]
  norm_num

-- The logistic function at `-log 9` is `1/10`.
private theorem sigmoid_neg_log_nine : sigmoid (-Real.log 9) = 1 / 10 := by
  rw [sigmoid_def, neg_neg, Real.exp_log (by norm_num)]
  norm_num

/-- `L = 4` steps, each right with probability `1/10` at the start, and `η = 1`: there is a run of
the outcome reward, and its answer is right with probability at least `1/2` only after at least
`2500` iterations. -/
example : ∃ θ : ℕ → Fin 4 → ℝ, (∀ j, sigmoid (θ 0 j) = 1 / 10) ∧
    (∀ n j, θ (n + 1) j = θ n j + 1 * (∏ i, sigmoid (θ n i)) * (1 - sigmoid (θ n j))) ∧
    ∀ n, 1 / 2 ≤ ∏ i, sigmoid (θ n i) → 2500 ≤ n := by
  let θ : ℕ → Fin 4 → ℝ := fun n ↦ Nat.rec (fun _ ↦ -Real.log 9)
    (fun _ v j ↦ v j + 1 * (∏ i, sigmoid (v i)) * (1 - sigmoid (v j))) n
  have hθ : ∀ n j, θ (n + 1) j = θ n j + 1 * (∏ i, sigmoid (θ n i)) * (1 - sigmoid (θ n j)) :=
    fun _ _ ↦ rfl
  have h0 : ∀ j, sigmoid (θ 0 j) = 1 / 10 := fun _ ↦ sigmoid_neg_log_nine
  refine ⟨θ, h0, hθ, fun n hn ↦ ?_⟩
  have h := (outcomeReward_steps_ge zero_le_one θ hθ).2.2 n hn
  beta_reduce at h
  have hP0 : ∏ i, sigmoid (θ 0 i) = (1 / 10) ^ 4 := by simp [h0]
  rw [hP0] at h
  norm_num at h
  have : (2499 : ℝ) < n := by linarith
  exact_mod_cast this

/-- `L = 4` steps, each right with probability `1/10` at the start, and `η = 1`: there is a run of
the step rewards; every step is right with probability more than `1/2` after `50` iterations, and
the answer is right with probability at least `1/2` after `82` iterations. -/
example : ∃ θ : ℕ → Fin 4 → ℝ, (∀ j, sigmoid (θ 0 j) = 1 / 10) ∧
    (∀ n j, θ (n + 1) j = θ n j + 1 * sigmoid (θ n j) * (1 - sigmoid (θ n j))) ∧
    (∀ j, 1 / 2 < sigmoid (θ 50 j)) ∧ 1 / 2 ≤ ∏ j, sigmoid (θ 82 j) := by
  let θ : ℕ → Fin 4 → ℝ := fun n ↦ Nat.rec (fun _ ↦ -Real.log 9)
    (fun _ v j ↦ v j + 1 * sigmoid (v j) * (1 - sigmoid (v j))) n
  have hθ : ∀ n j, θ (n + 1) j = θ n j + 1 * sigmoid (θ n j) * (1 - sigmoid (θ n j)) :=
    fun _ _ ↦ rfl
  have h0 : ∀ j, sigmoid (θ 0 j) = 1 / 10 := fun _ ↦ sigmoid_neg_log_nine
  have hn : ∀ j, 1 / sigmoid (θ 0 j) ≤ (50 : ℕ) * ((1 : ℝ) / 4 / (1 + 1 / 4)) := fun j ↦ by
    rw [h0]; norm_num
  exact ⟨θ, h0, hθ, ((stepRewards_steps_le zero_le_one θ hθ).2.2.1 50 hn).1,
    (stepRewards_steps_le zero_le_one θ hθ).2.2.2 50 32 hn (by norm_num)⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.StepRewards
