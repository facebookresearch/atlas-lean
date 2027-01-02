/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.EligibilityTraces

/-!
# Tests for true online TD(λ)

* With `λ = 0` the λ-return is the one-step return, and true online TD(λ) is TD(0).
* With `λ = 1` the λ-return cut at `h` is the `(h - k)`-step return, with no weighting.
* Two steps with one real feature, `φ = (1, 1, 0, 0, …)`, `γ = λ = 1`, `α = 1/2`, rewards
  `R₁ = 1`, `R₂ = 0` and initial weight `0`: the online λ-return algorithm and true online TD(λ)
  give `θ₂ = 1/4`, while TD(λ) with accumulating traces gives `0`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.EligibilityTraces

open Cslib.Algorithms.Lean.MarkovDecision.TrueOnline Finset

-- `λ = 0`: the λ-return is the one-step return.
example (γ : ℝ) (R b : ℕ → ℝ) {k h : ℕ} (hkh : k < h) :
    lambdaReturn γ 0 R b k h = R (k + 1) + γ * b (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = k + m + 1 := ⟨h - k - 1, by omega⟩
  rcases m with _ | m
  · simp [lambdaReturn, nStepReturn]
  · rw [lambdaReturn, show k + (m + 1) + 1 - k - 1 = m + 1 by omega, Finset.sum_range_succ',
      pow_zero, zero_pow (by omega), zero_mul, add_zero]
    simp [nStepReturn]

-- `λ = 1`: the λ-return cut at `h` is the `(h - k)`-step return.
example (γ : ℝ) (R b : ℕ → ℝ) (k h : ℕ) :
    lambdaReturn γ 1 R b k h = nStepReturn γ R b k (h - k) := by
  simp [lambdaReturn]

-- `λ = 0`: true online TD(λ) is TD(0).
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ} {α R : ℕ → ℝ}
    {φ : ℕ → E} {θ e : ℕ → E} (he0 : e 0 = α 0 • φ 0)
    (he : ∀ t, e (t + 1) = (γ * 0) • e t + α (t + 1) • φ (t + 1) -
      (α (t + 1) * (γ * 0) * inner ℝ (e t) (φ (t + 1))) • φ (t + 1))
    (hθ : ∀ t, θ (t + 1) = θ t +
      (R (t + 1) + γ * inner ℝ (θ t) (φ (t + 1)) - inner ℝ (θ (t - 1)) (φ t)) • e t +
        (α t * (inner ℝ (θ (t - 1)) (φ t) - inner ℝ (θ t) (φ t))) • φ t) (t : ℕ) :
    θ (t + 1) = θ t +
      (α t * (R (t + 1) + γ * inner ℝ (θ t) (φ (t + 1)) - inner ℝ (θ t) (φ t))) • φ t := by
  have het : ∀ t, e t = α t • φ t := fun t => by
    cases t with
    | zero => exact he0
    | succ t => rw [he]; simp
  rw [hθ, het]
  module

section TwoSteps

/-- The features `1, 1, 0, 0, …` of the two-step example. -/
noncomputable def feature (t : ℕ) : ℝ := if t < 2 then 1 else 0

/-- The rewards `R₁ = 1` and `R_t = 0` otherwise. -/
noncomputable def reward (t : ℕ) : ℝ := if t = 1 then 1 else 0

/-- The weights of true online TD(λ): `0, 1/2, 1/4, 1/4, …`. -/
noncomputable def weights (t : ℕ) : ℝ := if t = 0 then 0 else if t = 1 then 1 / 2 else 1 / 4

/-- The dutch traces: `1/2, 3/4, 3/4, …`. -/
noncomputable def traces (t : ℕ) : ℝ := if t = 0 then 1 / 2 else 3 / 4

theorem traces_succ (t : ℕ) :
    traces (t + 1) = ((1 : ℝ) * 1) • traces t + (1 / 2 : ℝ) • feature (t + 1) -
    ((1 / 2 : ℝ) * (1 * 1) * inner ℝ (traces t) (feature (t + 1))) • feature (t + 1) := by
  rcases t with _ | t <;> norm_num [traces, feature]

theorem weights_succ (t : ℕ) : weights (t + 1) = weights t +
    (reward (t + 1) + 1 * inner ℝ (weights t) (feature (t + 1)) -
      inner ℝ (weights (t - 1)) (feature t)) • traces t +
    ((1 / 2 : ℝ) * (inner ℝ (weights (t - 1)) (feature t) -
      inner ℝ (weights t) (feature t))) • feature t := by
  rcases t with _ | _ | t <;> norm_num [weights, traces, feature, reward]

-- The online λ-return algorithm gives `θ₂ = 1/4`, as true online TD(λ).
example {Θ : ℕ → ℕ → ℝ}
    (hΘ : IsOnlineLambdaReturn 1 1 (fun _ => 1 / 2) reward feature 0 Θ) : Θ 2 2 = 1 / 4 := by
  have h := (eq_onlineLambdaReturn_of_trueOnline 1 1 (fun _ => 1 / 2) reward feature 0).2 Θ hΘ
    weights traces (by simp [weights]) (by simp [traces, feature]) traces_succ weights_succ 2
  rw [← h]
  simp [weights]

-- TD(λ) with accumulating traces gives `0` after the same two steps.
example {θa ea : ℕ → ℝ} (hθ0 : θa 0 = 0) (he0 : ea 0 = feature 0)
    (he : ∀ t, ea (t + 1) = 1 * 1 * ea t + feature (t + 1))
    (hθ : ∀ t, θa (t + 1) = θa t +
      1 / 2 * (reward (t + 1) + 1 * θa t * feature (t + 1) - θa t * feature t) * ea t) :
    θa 2 = 0 := by
  rw [hθ, hθ, he, he0, hθ0]
  norm_num [feature, reward]

end TwoSteps

end CSLibExtTest.Algorithms.Lean.MDP.EligibilityTraces
