/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.PeriodicPolicies

/-!
# Tests for periodic policies from approximate value iteration

* With period `1` the periodic policy is the last greedy rule, and the theorem gives the
  finite-time bound for approximate value iteration with a greedy policy, without assuming a
  nonempty state space, with errors only before step `n` and one rule, greedy for `V n`.
* One state, one action with reward `1` and `γ = 1/2`, so that the optimal value is `2`; estimates
  `V₀ = 0` and `V₁ = 3/2`, one step of error `1/2`, and period `2`: the bound evaluates to `2`,
  where the bound for the greedy rule evaluates to `3`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PeriodicPolicies

open Cslib.Algorithms.Lean.MarkovDecision

section Stationary

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

example {V : ℕ → S → ℝ} {π : S → A} {ε : ℝ} {n : ℕ}
    (hstep : ∀ k < n, dist (bellman M γ (V k)) (V (k + 1)) ≤ ε)
    (hgreedy : policyBellman M γ π (V n) = bellman M γ (V n)) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
      2 * γ / (1 - γ) * (γ ^ n * dist (optimalValue M γ hM hγ0 hγ1) (V 0) +
        (1 - γ ^ n) * (ε / (1 - γ))) := by
  have h := dist_optimalValue_markovValue_periodicPolicy_le hM hγ0 hγ1 (π := fun _ => π) one_pos
    (by omega : 1 ≤ n + 1) hstep (fun k h1 h2 => by rwa [show k = n by omega])
  have hσ : periodicPolicy (fun _ => π) n 1 = fun _ => π := rfl
  rwa [hσ, markovValue_const hM hγ0 hγ1, pow_one] at h

end Stationary

section OneState

/-- One state and one action, with reward `1`. -/
def unitMDP : MDP Unit Unit ℝ := ⟨fun _ _ => 1, fun _ _ _ => 1⟩

theorem unitMDP_stochastic : unitMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [unitMDP]⟩

theorem bellman_unitMDP (V : Unit → ℝ) :
    bellman unitMDP (1 / 2) V = fun _ => 1 + 1 / 2 * V () := by
  funext s
  simp [bellman, qValue, unitMDP]

theorem optimalValue_unitMDP :
    optimalValue unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num) = fun _ => 2 :=
  (eq_optimalValue_of_bellman_eq unitMDP_stochastic (by norm_num) (by norm_num)
    (by rw [bellman_unitMDP]; norm_num)).symm

/-- The estimates `V₀ = 0` and `Vₖ = 3/2` for `k ≥ 1`. -/
noncomputable def estimates (k : ℕ) (_ : Unit) : ℝ := if k = 0 then 0 else 3 / 2

theorem estimates_zero : estimates 0 = fun _ => 0 := funext fun _ => by simp [estimates]

theorem estimates_one : estimates 1 = fun _ => 3 / 2 := funext fun _ => by simp [estimates]

example : dist (optimalValue unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num))
    (markovValue unitMDP (1 / 2) (periodicPolicy (fun _ _ => ()) 1 2)) ≤ 2 := by
  have hgreedy : ∀ k, policyBellman unitMDP (1 / 2) (fun _ => ()) (estimates k) =
      bellman unitMDP (1 / 2) (estimates k) := fun k => by
    funext s
    simp [policyBellman, bellman]
  have h := dist_optimalValue_markovValue_periodicPolicy_le unitMDP_stochastic (by norm_num)
    (by norm_num) (V := estimates) (π := fun _ _ => ()) (ε := 1 / 2) (n := 1) (ℓ := 2)
    (by norm_num) (by norm_num) (fun k hk => by
      obtain rfl : k = 0 := by omega
      rw [bellman_unitMDP, estimates_zero, estimates_one, dist_pi_const, Real.dist_eq]
      norm_num) (fun k _ _ => hgreedy k)
  refine h.trans (le_of_eq ?_)
  rw [optimalValue_unitMDP, estimates_zero, dist_pi_const, Real.dist_eq]
  norm_num

-- The bound for the greedy rule of the last estimate, with the same data, evaluates to `3`.
example : 2 * (1 / 2 : ℝ) / (1 - 1 / 2) *
    ((1 / 2) ^ 1 * 2 + (1 - (1 / 2) ^ 1) * ((1 / 2) / (1 - 1 / 2))) = 3 := by
  norm_num

end OneState

end CSLibExtTest.Algorithms.Lean.MDP.PeriodicPolicies
