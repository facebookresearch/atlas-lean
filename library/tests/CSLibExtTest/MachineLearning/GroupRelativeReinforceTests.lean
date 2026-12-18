/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GroupRelativeReinforce
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Group-relative REINFORCE tests

Closed checks of `direction`, `consistencyLoss` and `hasGradientAt_consistencyLoss`: the identity
on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) at `τ = 1`, where the factor is `1/2`; the direction
vanishes when all rewards are equal, as the group-mean baseline cancels them; at `θ = θₜ` the
loss is the reward spread `(1/K²) ∑_{i<j} (rᵢ - rⱼ)² / (1 + τ)²`; and a two-response example on
`ℝ` with the unnormalized positive scores `exp (θ y)` in place of `π_θ(y)`, where both sides are
computed. The identity needs no normalization, and these scores are no probabilities: at `θ = 0`
both responses score `1`. The definitions involve real logarithms and gradients and are not
executable.
-/

namespace Cslib.MachineLearning.GroupRelativeReinforce

open Finset
open scoped Gradient

-- The identity on `ℝ^d` at `τ = 1`: `-∇ L̂(θₜ) = (1/2) g`.
example {d K : ℕ} {X Y : Type*} (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (r : X → Y → ℝ)
    (x : X) (y : Fin K → Y) (θₜ : EuclideanSpace ℝ (Fin d))
    (hπ : ∀ i, DifferentiableAt ℝ (fun θ => Real.log (π θ x (y i))) θₜ) :
    -∇ (consistencyLoss π r x y 1 θₜ) θₜ = (1 / 2 : ℝ) • direction π r x y θₜ := by
  rw [neg_gradient_consistencyLoss π r x y 1 θₜ hπ]
  norm_num

-- Equal rewards: every centred reward `rᵢ - r̄` is `0`, so the direction is `0`.
example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ℕ} (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin K → Y) (θₜ : E) (c : ℝ)
    (hr : ∀ i, r x (y i) = c) :
    direction π r x y θₜ = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [direction]
  · simp [direction, hr, hK.ne']

-- At `θ = θₜ` the log-ratio terms vanish and the loss is the spread of the rewards.
example {E X Y : Type*} {K : ℕ} (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin K → Y)
    (τ : ℝ) (θₜ : E) :
    consistencyLoss π r x y τ θₜ θₜ =
      1 / (K : ℝ) ^ 2 * ∑ i, ∑ j ∈ Ioi i, (r x (y i) - r x (y j)) ^ 2 / (1 + τ) ^ 2 := by
  simp [consistencyLoss]

-- Two responses `3` and `5` on `ℝ`, rewarded by their own value, with the unnormalized positive
-- scores `exp (θ y)` in place of `π_θ(y)`: the identity needs no normalization. Here
-- `∇_θ log exp (θ y) = y` and `r̄ = 4`, so `g = ((3 - 4) 3 + (5 - 4) 5) / 2 = 1`.
example (θ : ℝ) :
    direction (fun θ (_ : Unit) (y : ℝ) => Real.exp (θ * y)) (fun _ y => y) () ![3, 5] θ = 1 := by
  simp [direction, Fin.sum_univ_two, gradient_eq_deriv']
  norm_num

-- The same scores through the identity: `-∇ L̂(θ) = 2τ / (1 + τ)²` for every `τ`.
example (θ τ : ℝ) :
    -∇ (consistencyLoss (fun θ (_ : Unit) (y : ℝ) => Real.exp (θ * y)) (fun _ y => y) ()
      ![3, 5] τ θ) θ = 2 * τ / (1 + τ) ^ 2 := by
  rw [neg_gradient_consistencyLoss _ _ _ _ _ _ fun i => by
    simp only [Real.log_exp]
    fun_prop]
  simp [direction, Fin.sum_univ_two, gradient_eq_deriv']
  norm_num

end Cslib.MachineLearning.GroupRelativeReinforce
