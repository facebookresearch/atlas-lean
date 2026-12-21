/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.EpisodicTotalVariance
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Tests for the law of total variance for episodic returns

* The next-state variance of a constant function is `0`.
* With one stage the return is the reward of the initial state, so its variance is `0`.
* A two-stage process on two states and one action: at stage `0` every reward is `0` and the next
  state is drawn uniformly, and at stage `1` the reward is `1` in the state `true` and `0` in the
  state `false`. The value at stage `1` is the reward of stage `1`, its next-state variance at
  stage `0` is `1/4`, and the return, the stage-`1` reward of a uniformly drawn state, has
  variance `1/4` from every initial state.
* The expected sum of the next-state variances is at most `H²`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.EpisodicTotalVarianceTest

open Cslib.Algorithms.Lean.MarkovDecision
open scoped ENNReal

/-- The masses of a probability mass function on a finite type sum to `1`. -/
theorem sum_toReal_apply {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h1 : ∑ a, p a = 1 := (tsum_fintype (fun a => p a)).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, h1, ENNReal.toReal_one]

/-! ## The next-state variance of a constant -/

/-- The next-state variance of a constant function is `0`. -/
example {S A : Type*} [Fintype S] [Finite A] {H : ℕ} (M : CountableEpisodicMDP S A H) (h : Fin H)
    (c : ℝ) (x : S) (a : A) : M.nextStateVariance h (fun _ => c) x a = 0 := by
  rw [CountableEpisodicMDP.nextStateVariance, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_toReal_apply]
  ring

/-! ## One stage: the variance of the return is `0` -/

/-- With one stage, the return is the reward of the initial state, and its variance is `0`. -/
example {S A : Type*} [Fintype S] [Finite A] (M : CountableEpisodicMDP S A 1) (π : Fin 1 → S → A)
    (x : S) :
    ∑ ω, (M.trajectoryLaw π 1 0 (by omega) x ω).toReal *
      (M.trajectoryReturn π 1 0 (by omega) ω - M.value π 0 x) ^ 2 = 0 := by
  rw [(M.return_variance_eq_sum_nextStateVariance π x).1]
  have hV : M.value π (Fin.succ 0) = fun _ => 0 := funext fun y => (M.value_bellman π).2.2.1 y
  simp only [Fin.sum_univ_one, hV, CountableEpisodicMDP.nextStateVariance]
  simp

/-! ## Two stages: a uniformly drawn state -/

/-- Two stages on two states and one action. At stage `0` every reward is `0` and the next state
is drawn uniformly; at stage `1` the reward is `1` in the state `true` and `0` in the state
`false`, and the next state is `true`. -/
noncomputable def coin : CountableEpisodicMDP Bool Unit 2 where
  reward h y _ := if h = 1 then (if y then 1 else 0) else 0
  reward_mem_Icc h y _ := by split_ifs <;> simp
  trans h _ _ := if h = 0 then PMF.uniformFintype Bool else PMF.pure true

/-- The value at stage `1` is the reward of stage `1`. -/
theorem coin_value_one (π : Fin 2 → Bool → Unit) (y : Bool) :
    coin.value π 1 y = if y then 1 else 0 := by
  have h := ((coin.value_bellman π).2.1 1 y).trans ((coin.value_bellman π).1 1 y (π 1 y))
  rw [show (Fin.succ 1 : Fin 3) = Fin.last 2 from rfl] at h
  simp only [(coin.value_bellman π).2.2.1, mul_zero, Finset.sum_const_zero, add_zero] at h
  rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, h]
  simp [coin]

/-- At stage `0`, the next-state variance of the value of stage `1` is `1/2 - (1/2)² = 1/4`. -/
theorem coin_nextStateVariance_zero (π : Fin 2 → Bool → Unit) (x : Bool) (a : Unit) :
    coin.nextStateVariance 0 (coin.value π (Fin.succ 0)) x a = 1 / 4 := by
  have hV : coin.value π (Fin.succ 0) = fun y => if y then 1 else 0 := funext (coin_value_one π)
  rw [hV, CountableEpisodicMDP.nextStateVariance]
  simp [coin]
  norm_num

/-- At stage `1`, the next value is `0`, and so is its next-state variance. -/
theorem coin_nextStateVariance_one (π : Fin 2 → Bool → Unit) (x : Bool) (a : Unit) :
    coin.nextStateVariance 1 (coin.value π (Fin.succ 1)) x a = 0 := by
  have hV : coin.value π (Fin.succ 1) = fun _ => 0 :=
    funext fun y => (coin.value_bellman π).2.2.1 y
  rw [hV]
  simp [CountableEpisodicMDP.nextStateVariance]

/-- The return, the stage-`1` reward of a uniformly drawn state, has variance `1/4` from every
initial state. -/
example (π : Fin 2 → Bool → Unit) (x : Bool) :
    ∑ ω, (coin.trajectoryLaw π 2 0 (by omega) x ω).toReal *
      (coin.trajectoryReturn π 2 0 (by omega) ω - coin.value π 0 x) ^ 2 = 1 / 4 := by
  rw [(coin.return_variance_eq_sum_nextStateVariance π x).1]
  have h : ∀ ω : Fin 3 → Bool, ∑ h : Fin 2, coin.nextStateVariance h (coin.value π h.succ)
      (ω h.castSucc) (π h (ω h.castSucc)) = 1 / 4 := fun ω => by
    rw [Fin.sum_univ_two, coin_nextStateVariance_zero, coin_nextStateVariance_one, add_zero]
  simp_rw [h, ← Finset.sum_mul, sum_toReal_apply, one_mul]

/-! ## The bound -/

/-- The expected sum of the next-state variances is at most `H²`. -/
example {S A : Type*} [Fintype S] [Finite A] {H : ℕ} (M : CountableEpisodicMDP S A H)
    (π : Fin H → S → A) (x : S) :
    ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
      ∑ h : Fin H, M.nextStateVariance h (M.value π h.succ) (ω h.castSucc)
        (π h (ω h.castSucc)) ≤ (H : ℝ) ^ 2 :=
  (M.return_variance_eq_sum_nextStateVariance π x).2.2

end Cslib.Algorithms.Lean.MarkovDecision.EpisodicTotalVarianceTest
