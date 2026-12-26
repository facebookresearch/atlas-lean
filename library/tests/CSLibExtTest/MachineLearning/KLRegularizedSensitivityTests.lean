/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.KLRegularizedSensitivity
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Tests for the sensitivity of the KL-regularized optimal policy

One prompt and two responses: the reference distribution gives `true` probability `p`, and the
reward is `1` on `true` and `0` on `false`.

* The optimal policy gives `true` probability `p e^{1/β} / (p e^{1/β} + 1 - p)`.
* For `p = 1/2` and `β = 1`, the expected reward and the divergence both have derivative
  `-e / (e + 1)^2`.
* The derivative of the optimal value, applied to the reward of `true`, is the probability of
  `true` under the optimal policy.
* For `0 < p < 1` the expected reward is strictly decreasing in the temperature.
* A constant reward, with any reference distribution, gives derivatives `0`.
-/

open Cslib.MachineLearning Cslib.MachineLearning.KLRegularizedReward

namespace CSLibExtTest.MachineLearning.KLRegularizedSensitivity

private noncomputable def ref (p : Set.Icc (0 : ℝ) 1) : Unit → PMF Bool := fun _ =>
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then (p : ℝ) else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add p.2.1 (by linarith [p.2.2])]
    simp)

private theorem ref_toReal (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    (ref p () b).toReal = if b then (p : ℝ) else 1 - p := by
  rw [ref, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact p.2.1
  · linarith [p.2.2]

private def win : Unit × Bool → ℝ := fun z => if z.2 then 1 else 0

private theorem partitionFunction_win (p : Set.Icc (0 : ℝ) 1) (β : ℝ) :
    partitionFunction win (ref p) β () = p * Real.exp (1 / β) + (1 - p) := by
  simp [partitionFunction, ref_toReal, win]

private theorem optimalPolicy_win (p : Set.Icc (0 : ℝ) 1) (β : ℝ) (b : Bool) :
    (optimalPolicy win (ref p) β () b).toReal =
      if b then p * Real.exp (1 / β) / (p * Real.exp (1 / β) + (1 - p))
      else (1 - p) / (p * Real.exp (1 / β) + (1 - p)) := by
  rw [optimalPolicy_toReal, partitionFunction_win, ref_toReal]
  cases b <;> simp [win]

-- The optimal policy gives `true` probability `p e^{1/β} / (p e^{1/β} + 1 - p)`.
example (p : Set.Icc (0 : ℝ) 1) (β : ℝ) :
    (optimalPolicy win (ref p) β () true).toReal =
      p * Real.exp (1 / β) / (p * Real.exp (1 / β) + 1 - p) := by
  rw [optimalPolicy_win]
  simp only [↓reduceIte]
  ring_nf

private noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

-- For `p = 1/2` and `β = 1`: the variance of the reward is `e / (e + 1)^2`, so both derivatives
-- are `-e / (e + 1)^2`.
example :
    HasDerivAt (fun b => ∑ y, (optimalPolicy win (ref half) b () y).toReal * win ((), y))
        (-(Real.exp 1 / (Real.exp 1 + 1) ^ 2)) 1 ∧
      HasDerivAt
        (fun b => (InformationTheory.klDiv (optimalPolicy win (ref half) b ()).toMeasure
          (ref half ()).toMeasure).toReal)
        (-(Real.exp 1 / (Real.exp 1 + 1) ^ 2)) 1 := by
  obtain ⟨hm, hk, -⟩ := hasDerivAt_expectedReward_klDiv_optimalPolicy win (ref half) () one_pos
  have hv : ∑ y, (optimalPolicy win (ref half) 1 () y).toReal *
      (win ((), y) - ∑ y', (optimalPolicy win (ref half) 1 () y').toReal * win ((), y')) ^ 2 =
        Real.exp 1 / (Real.exp 1 + 1) ^ 2 := by
    simp only [Fintype.sum_bool, optimalPolicy_win, win, half, div_one, ↓reduceIte,
      Bool.false_eq_true]
    have he := Real.exp_pos 1
    field_simp
    ring
  rw [hv] at hm hk
  exact ⟨hm.congr_deriv (by ring), hk.congr_deriv (by ring)⟩

-- The derivative of the optimal value, applied to the reward of `true`, is the probability of
-- `true` under the optimal policy.
example (p : Set.Icc (0 : ℝ) 1) :
    (∑ y, (optimalPolicy win (ref p) 1 () y).toReal •
        (ContinuousLinearMap.proj y : (Bool → ℝ) →L[ℝ] ℝ)) (fun b => if b then 1 else 0) =
      (optimalPolicy win (ref p) 1 () true).toReal := by
  have _ := hasFDerivAt_mul_log_partitionFunction win (ref p) one_ne_zero ()
  simp

-- For `0 < p < 1`, the expected reward is strictly decreasing in the temperature.
example (p : Set.Icc (0 : ℝ) 1) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    StrictAntiOn (fun b => ∑ y, (optimalPolicy win (ref p) b () y).toReal * win ((), y))
      (Set.Ioi 0) := by
  have hne : ∀ b, ref p () b ≠ 0 := by
    intro b h
    have h' := congrArg ENNReal.toReal h
    rw [ref_toReal, ENNReal.toReal_zero] at h'
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h'
      linarith
    · simp only [↓reduceIte] at h'
      linarith
  exact ((antitoneOn_expectedReward_klDiv_optimalPolicy win (ref p) ()).2
    ⟨true, false, hne true, hne false, by simp [win]⟩).1

-- A constant reward gives derivatives `0`, with any reference distribution.
example {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (πref : Unit → PMF Y) (c β : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun b => ∑ y, (optimalPolicy (fun _ => c) πref b () y).toReal * c) 0 β ∧
      HasDerivAt (fun b => (InformationTheory.klDiv
        (optimalPolicy (fun _ => c) πref b ()).toMeasure (πref ()).toMeasure).toReal) 0 β := by
  obtain ⟨hm, hk, -⟩ :=
    hasDerivAt_expectedReward_klDiv_optimalPolicy (fun _ => c) πref () hβ
  have h1 : ∑ y, (optimalPolicy (fun _ => c) πref β () y).toReal = 1 :=
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _
  have hv : ∑ y, (optimalPolicy (fun _ => c) πref β () y).toReal *
      (c - ∑ y', (optimalPolicy (fun _ => c) πref β () y').toReal * c) ^ 2 = 0 := by
    rw [← Finset.sum_mul, h1, one_mul, ← Finset.sum_mul, h1, one_mul, sub_self]
    simp
  rw [hv, neg_zero, zero_div] at hm hk
  exact ⟨hm, hk⟩

end CSLibExtTest.MachineLearning.KLRegularizedSensitivity
