/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.SamplingTemperature

/-!
# Tests for sampling at another temperature in the policy gradient

* Two answers with logits `log 2` and `0`, sampled at `τ = 1/2`: `π = (2/3, 1/3)` and
  `μ = (4/5, 1/5)`. For a constant reward `c` and a baseline `b`, the mean update direction is
  `(c - b)(2/15, -2/15)`; for `c = 1` and `b = 0` the probability `2/3` of the first answer does
  not decrease along it, for every step size.
* At `τ = 1`, the sampling law is the policy: with the mean reward as baseline the update is the
  gradient of the expected reward, and for a constant reward the direction is `0` for every
  baseline.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SamplingTemperature

open Finset MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.VerifiableRewards
open Real (softmax)

-- The logits `(log 2, 0)`.
private noncomputable def θ : Fin 2 → ℝ := ![Real.log 2, 0]

-- The policy `π = (2/3, 1/3)`.
private theorem softmax_θ : softmax θ = ![2 / 3, 1 / 3] := by
  funext y
  fin_cases y <;>
    simp [softmax, θ, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 2)] <;> norm_num

-- The sampling law at `τ = 1/2`: `μ = (4/5, 1/5)`.
private theorem softmax_θ_half : softmax (fun y ↦ θ y / (1 / 2)) = ![4 / 5, 1 / 5] := by
  have e : Real.exp (Real.log 2 * 2) = 4 := by
    rw [show Real.log 2 * 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  funext y
  fin_cases y <;> simp [softmax, θ, Fin.sum_univ_two, e] <;> norm_num

/-- Logits `(log 2, 0)` at `τ = 1/2` with a constant reward: the direction is
`(c - b)(2/15, -2/15)`. -/
example (c b : ℝ) :
    (fun z ↦ expectation (softmax fun y ↦ θ y / (1 / 2))
      fun y ↦ (c - b) * ((if y = z then 1 else 0) - softmax θ z)) =
      ![(c - b) * (2 / 15), (c - b) * (-2 / 15)] := by
  funext z
  refine ((sampling_temperature_constant_reward θ (1 / 2) c b).1 z).trans ?_
  rw [softmax_θ, softmax_θ_half]
  fin_cases z
  · show (c - b) * (4 / 5 - 2 / 3) = (c - b) * (2 / 15)
    ring
  · show (c - b) * (1 / 5 - 1 / 3) = (c - b) * (-2 / 15)
    ring

/-- Logits `(log 2, 0)` at `τ = 1/2`, reward `1` and baseline `0`: along the direction the
probability `2/3` of the first answer does not decrease, for every step size. -/
example (η : ℝ) (hη : 0 ≤ η) :
    2 / 3 ≤ softmax (θ + η • fun z ↦ expectation (softmax fun y ↦ θ y / (1 / 2))
      fun y ↦ (1 - 0) * ((if y = z then 1 else 0) - softmax θ z)) 0 := by
  have h := ((sampling_temperature_constant_reward θ (1 / 2) 1 0).2.2.1 (by norm_num)
    (by norm_num) (by norm_num)).2 0 (fun y ↦ by
      fin_cases y <;> simp [θ, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) η hη
  refine le_trans (le_of_eq ?_) h
  rw [softmax_θ]
  simp

/-- At `τ = 1`, with the mean reward as baseline, the mean update is the gradient of the expected
reward. -/
example {Y : Type*} [Fintype Y] [DecidableEq Y] (θ r : Y → ℝ) (z : Y) :
    expectation (softmax fun y ↦ θ y / 1) (fun y ↦
        (r y - expectation (softmax fun y ↦ θ y / 1) r) *
          ((if y = z then 1 else 0) - softmax θ z)) =
      softmax θ z * (r z - expectation (softmax θ) r) := by
  have h := (sampling_temperature_mean_update θ r one_ne_zero
    (expectation (softmax fun y ↦ θ y / 1) r)).2.2 rfl z
  simpa using h

/-- At `τ = 1`, for a constant reward, the direction is `0` for every baseline. -/
example {Y : Type*} [Fintype Y] [DecidableEq Y] (θ : Y → ℝ) (c b : ℝ) :
    (fun z ↦ expectation (softmax fun y ↦ θ y / 1)
      fun y ↦ (c - b) * ((if y = z then 1 else 0) - softmax θ z)) = 0 :=
  ((sampling_temperature_constant_reward θ 1 c b).2.1).2 (Or.inr (Or.inl rfl))

end CSLibExtTest.MachineLearning.VerifiableRewards.SamplingTemperature
