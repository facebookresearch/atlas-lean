/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PerformativePrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for retraining a forecast that changes its own event

All examples take $a = b = 1/4$: the event has probability $1/4 + \theta/4$ after the forecast
$\theta$.

* The self-fulfilling forecast is $1/3$, and retraining from $0$ gives
  $\theta_k = 1/3 - (1/4)^k/3$ and converges to $1/3$.
* The performative risk is $2/9$ at $1/3$ and $7/32$ at $1/4$, where the event has probability
  $5/16$; every forecast other than $1/4$ has a larger risk, so the self-fulfilling forecast is not
  a minimizer.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.MachineLearning.PerformativePrediction

open Cslib.MachineLearning.PerformativePrediction Filter Topology

/-- For $a = b = 1/4$, the forecast $1/3$ is self-fulfilling, and it is the only one. -/
example : (1 / 4 : ℝ) + 1 / 4 * (1 / 3) = 1 / 3 ∧
    ∀ θ : ℝ, 1 / 4 + 1 / 4 * θ = θ → θ = 1 / 3 := by
  refine ⟨by norm_num, fun θ h => ?_⟩
  rw [add_mul_eq_self_iff (by norm_num)] at h
  rw [h]; norm_num

/-- For $a = b = 1/4$, retraining from $0$ gives $\theta_k = 1/3 - (1/4)^k/3$ and converges to
$1/3$. -/
example (k : ℕ) : (fun θ : ℝ => 1 / 4 + 1 / 4 * θ)^[k] 0 = 1 / 3 - (1 / 4) ^ k / 3 ∧
    Tendsto (fun k => (fun θ : ℝ => 1 / 4 + 1 / 4 * θ)^[k] 0) atTop (𝓝 (1 / 3)) := by
  have h := retrain_sub (1 / 4) (1 / 4) 0 (by norm_num) k
  have e : (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 := by norm_num
  rw [e] at h
  refine ⟨by linarith, ?_⟩
  have t := tendsto_retrain (a := 1 / 4) (b := 1 / 4) (by norm_num [abs_of_pos]) 0
  rwa [e] at t

/-- For $a = b = 1/4$, the performative risk is $2/9$ at the self-fulfilling forecast $1/3$ and
$7/32$ at $1/4$, where the event has probability $5/16$. -/
example : perfRisk (1 / 4) (1 / 4) (1 / 3) = 2 / 9 ∧ perfRisk (1 / 4) (1 / 4) (1 / 4) = 7 / 32 ∧
    (7 / 32 : ℝ) < 2 / 9 ∧ (1 / 4 : ℝ) + 1 / 4 * (1 / 4) = 5 / 16 := by
  unfold perfRisk
  norm_num

/-- For $a = b = 1/4$, every forecast other than $1/4$ has a larger performative risk, and the
self-fulfilling forecast $1/3$ is not a minimizer. -/
example : (∀ θ, θ ≠ 1 / 4 → perfRisk (1 / 4) (1 / 4) (1 / 4) < perfRisk (1 / 4) (1 / 4) θ) ∧
    ¬ ∀ θ, perfRisk (1 / 4) (1 / 4) (1 / 3) ≤ perfRisk (1 / 4) (1 / 4) θ := by
  have e : (2 * (1 / 4) - 1 / 4 : ℝ) / (2 * (1 - 2 * (1 / 4))) = 1 / 4 := by norm_num
  have h := (perfRisk_eq (a := 1 / 4) (b := 1 / 4) (by norm_num)).2
  rw [e] at h
  refine ⟨h, fun hmin => ?_⟩
  have e' : (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 := by norm_num
  have := (stable_isMin_iff (a := 1 / 4) (b := 1 / 4) (by norm_num)).1 (by rw [e']; exact hmin)
  rw [e'] at this
  norm_num at this

end CSLibExtTest.MachineLearning.PerformativePrediction
