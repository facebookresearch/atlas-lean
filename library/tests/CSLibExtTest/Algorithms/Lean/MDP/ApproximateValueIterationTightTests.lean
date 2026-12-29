/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIterationTight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Tests for the tightness of the loss bounds of approximate value and policy iteration

* With `γ = 1/2`, `ε = 1` and `N = 2`, the losses at the step `2` are `3` for both methods, the
  value of the general bound for approximate value iteration, and the loss of policy iteration is
  `0` at the step `3` and `3` again at the step `5`.
* For every `b < 2 γ ε / (1 - γ)^2` some chain has, for approximate policy iteration with errors at
  most `ε`, a loss above `b` at infinitely many steps: the constant of the asymptotic bound
  `limsup_dist_optimalValue_policyValue_le` cannot be lowered.
-/

open Filter
open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximateValueIterationTight

example : ∃ (V : ℕ → Fin 3 → ℝ) (π : ℕ → Fin 3 → Bool),
    V 0 = optimalValue (lossChain (1 / 2) 1 2) (1 / 2) (lossChain_stochastic _ _ _)
      (by norm_num) (by norm_num) ∧
    (∀ k, dist (bellman (lossChain (1 / 2) 1 2) (1 / 2) (V k)) (V (k + 1)) ≤ 1) ∧
    (∀ k, policyBellman (lossChain (1 / 2) 1 2) (1 / 2) (π k) (V k) =
      bellman (lossChain (1 / 2) 1 2) (1 / 2) (V k)) ∧
    dist (optimalValue (lossChain (1 / 2) 1 2) (1 / 2) (lossChain_stochastic _ _ _)
      (by norm_num) (by norm_num))
      (policyValue (lossChain (1 / 2) 1 2) (1 / 2) (lossChain_stochastic _ _ _)
        (by norm_num) (by norm_num) (π 2)) = 3 := by
  obtain ⟨-, ⟨P, V, π, -, h0, hstep, hgreedy, hle, -⟩, -⟩ :=
    lossChain_loss_eq (γ := 1 / 2) (c := 1) (by norm_num) (by norm_num) (by norm_num) 2
  refine ⟨V, π, h0, hstep, hgreedy, ?_⟩
  rw [hle 2 le_rfl, h0, dist_self]
  norm_num

example : ∃ μ : ℕ → Fin 3 → Bool,
    let Vs := optimalValue (lossChain (1 / 2) 1 2) (1 / 2) (lossChain_stochastic _ _ _)
      (by norm_num) (by norm_num)
    let V := fun n => policyValue (lossChain (1 / 2) 1 2) (1 / 2) (lossChain_stochastic _ _ _)
      (by norm_num) (by norm_num) (μ n)
    (∃ J : ℕ → Fin 3 → ℝ, (∀ k s, |J k s - V k s| ≤ 1) ∧
      ∀ k, policyBellman (lossChain (1 / 2) 1 2) (1 / 2) (μ (k + 1)) (J k) =
        bellman (lossChain (1 / 2) 1 2) (1 / 2) (J k)) ∧
    V 0 = Vs ∧ dist Vs (V 2) = 3 ∧ dist Vs (V 3) = 0 ∧ dist Vs (V 5) = 3 := by
  obtain ⟨-, -, μ, J, h0, hJ, hμ, hloss⟩ :=
    lossChain_loss_eq (γ := 1 / 2) (c := 1) (by norm_num) (by norm_num) (by norm_num) 2
  refine ⟨μ, ⟨J, hJ, hμ⟩, h0, ?_, ?_, ?_⟩ <;> rw [hloss] <;> norm_num

-- For every `b` below the constant `2 γ ε / (1 - γ)^2`, approximate policy iteration on some chain
-- has a loss above `b` at infinitely many steps.
example {γ ε b : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 ≤ ε)
    (hb : b < 2 * γ * ε / (1 - γ) ^ 2) :
    ∃ (N : ℕ) (μ : ℕ → Fin (N + 1) → Bool) (J : ℕ → Fin (N + 1) → ℝ),
      (∀ k s, |J k s - policyValue (lossChain γ ε N) γ (lossChain_stochastic _ _ _) hγ0 hγ1
        (μ k) s| ≤ ε) ∧
      (∀ k, policyBellman (lossChain γ ε N) γ (μ (k + 1)) (J k) =
        bellman (lossChain γ ε N) γ (J k)) ∧
      ∃ᶠ n in atTop, b < dist (optimalValue (lossChain γ ε N) γ (lossChain_stochastic _ _ _)
        hγ0 hγ1) (policyValue (lossChain γ ε N) γ (lossChain_stochastic _ _ _) hγ0 hγ1 (μ n)) := by
  have h1γ : 0 < 1 - γ := by linarith
  -- the attained values `2 γ ε (1 - γ^N) / (1 - γ)^2` tend to the constant
  have ht : Tendsto (fun N : ℕ => 2 * γ * ε * (1 - γ ^ N) / (1 - γ) ^ 2) atTop
      (nhds (2 * γ * ε / (1 - γ) ^ 2)) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_sub 1).const_mul
      (2 * γ * ε) |>.div_const ((1 - γ) ^ 2)
    simpa using this
  obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hb)).exists
  obtain ⟨-, -, μ, J, -, hJ, hμ, hloss⟩ := lossChain_loss_eq hγ0 hγ1 hε N
  refine ⟨N, μ, J, hJ, hμ, frequently_atTop.2 fun m => ⟨(N + 1) * m + N, by nlinarith, ?_⟩⟩
  rw [hloss, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact hN

end CSLibExtTest.Algorithms.Lean.MDP.ApproximateValueIterationTight
