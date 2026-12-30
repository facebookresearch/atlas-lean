/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.AsynchronousValueIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for asynchronous value iteration

* In the sup norm the Bellman operator contracts towards the optimal value with modulus `γ`, so
  after `K` sweeps asynchronous value iteration is within `γ^K` times the initial distance.
* A chain of states `0 → 1 → 2 → 3` with one action, reward `1` in state `2`, state `3` absorbing
  and `γ = 1/2`: the optimal value is `(1/4, 1/2, 1, 0)`. One Gauss–Seidel sweep in the order
  `3, 2, 1, 0` from `0` reaches it, while value iteration from `0` needs three steps.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.AsynchronousValueIteration

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

/-- After `K` sweeps, asynchronous value iteration is within `γ^K` times the initial distance of
the optimal value in the sup norm. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (U : ℕ → Set S) (x : ℕ → S → ℝ)
    (hxu : ∀ t s, s ∈ U t → x (t + 1) s = bellman M γ (x t) s)
    (hxk : ∀ t s, s ∉ U t → x (t + 1) s = x t s) (τ : ℕ → ℕ)
    (hτ : ∀ j s, ∃ u, τ j ≤ u ∧ u < τ (j + 1) ∧ s ∈ U u) (K t : ℕ) (ht : τ K ≤ t) :
    weightedMaxNorm (fun _ => 1) (x t - optimalValue M γ hM hγ0 hγ1) ≤
      γ ^ K * weightedMaxNorm (fun _ => 1) (x 0 - optimalValue M γ hM hγ0 hγ1) := by
  have h1 : ∀ _s : S, (0 : ℝ) < 1 := fun _ => zero_lt_one
  have hc : ∀ y, weightedMaxNorm (fun _ => 1) (bellman M γ y - optimalValue M γ hM hγ0 hγ1) ≤
      γ * weightedMaxNorm (fun _ => 1) (y - optimalValue M γ hM hγ0 hγ1) := by
    intro y
    have hd : ∀ s, |y s - optimalValue M γ hM hγ0 hγ1 s| ≤
        weightedMaxNorm (fun _ => 1) (y - optimalValue M γ hM hγ0 hγ1) := fun s => by
      simpa using abs_le_mul_weightedMaxNorm h1 (y - optimalValue M γ hM hγ0 hγ1) s
    refine weightedMaxNorm_le h1 (mul_nonneg hγ0 (weightedMaxNorm_nonneg h1 _)) fun s => ?_
    rw [one_mul, Pi.sub_apply, ← congrFun (bellman_optimalValue hM hγ0 hγ1) s]
    exact abs_bellman_sub_le hM hγ0 hd s
  exact ((weightedMaxNorm_asynchronous_iteration h1 hγ0 hγ1.le).1 _ hc U x hxu hxk).2.2.1 τ hτ
    K t ht

/-- The chain `0 → 1 → 2 → 3 → 3` with reward `1` in state `2`. -/
noncomputable def chain : MDP (Fin 4) Unit ℝ where
  reward s _ := if s = 2 then 1 else 0
  prob s _ s' := if s' = (if s = 3 then 3 else s + 1) then 1 else 0

theorem chain_stochastic : chain.Stochastic :=
  ⟨fun _ _ _ => by simp only [chain]; split_ifs <;> norm_num, fun s _ => by simp [chain]⟩

theorem bellman_chain (γ : ℝ) (V : Fin 4 → ℝ) (s : Fin 4) :
    bellman chain γ V s = (if s = 2 then 1 else 0) + γ * V (if s = 3 then 3 else s + 1) := by
  simp [bellman, qValue, chain]

theorem optimalValue_chain :
    optimalValue chain (1 / 2) chain_stochastic (by norm_num) (by norm_num) =
      ![1 / 4, 1 / 2, 1, 0] := by
  refine (eq_optimalValue_of_bellman_eq chain_stochastic (by norm_num) (by norm_num)
    (funext fun s => ?_)).symm
  rw [bellman_chain]
  fin_cases s <;> norm_num

/-- One Gauss–Seidel sweep in the order `3, 2, 1, 0` from `0` reaches the optimal value. -/
example : [3, 2, 1, 0].foldl (fun w s => Function.update w s (bellman chain (1 / 2) w s))
    (0 : Fin 4 → ℝ) = optimalValue chain (1 / 2) chain_stochastic (by norm_num) (by norm_num) := by
  rw [optimalValue_chain]
  funext s
  fin_cases s <;> norm_num [Function.update, bellman_chain]

/-- Value iteration from `0` is still wrong in state `0` after two steps and reaches the optimal
value after three. -/
example : valueIteration chain (1 / 2) 2 0 0 = 0 ∧
    valueIteration chain (1 / 2) 3 0 =
      optimalValue chain (1 / 2) chain_stochastic (by norm_num) (by norm_num) := by
  refine ⟨?_, ?_⟩
  · simp [valueIteration, bellman_chain]
  · rw [optimalValue_chain]
    funext s
    fin_cases s <;> norm_num [valueIteration, bellman_chain]

end CSLibExtTest.Algorithms.Lean.MDP.AsynchronousValueIteration
