/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MultiStepGreedyPolicyIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.MultiStepGreedyPolicyIteration` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.MultiStepGreedyPolicyIteration

open Cslib.Algorithms.Lean.MarkovDecision Filter

/-! ### Depth `1`: approximate policy iteration -/

section DepthOne

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : ℕ → S → A} {J : ℕ → S → ℝ} {δ : ℝ}

-- Main's greedy steps for `J k` are depth-`1` steps without error.
private theorem greedy_step (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k))
    (k : ℕ) (s : S) : bellman M γ (valueIteration M γ (1 - 1) (J k)) s - 0 ≤
      policyBellman M γ (μ (k + 1)) (valueIteration M γ (1 - 1) (J k)) s := by
  simp [valueIteration, hμ k]

-- Test section: depth `1` without step error gives the asymptotic bound for approximate
-- policy iteration, `limsup_dist_optimalValue_policyValue_le`.
example [Nonempty S] (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) :
    limsup (fun k => dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ k)))
      atTop ≤ 2 * γ * δ / (1 - γ) ^ 2 := by
  have h := (optimalValue_sub_policyValue_multiStepPI_le hM hγ0 hγ1 le_rfl hJ
    (greedy_step hμ)).2.2 inferInstance
  convert h using 1
  ring

-- Test section: depth `1` without step error also gives the finite bound
-- `optimalValue_sub_policyValue_approxPI_le`, with the extra factor `1 - γ ^ k`.
example (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) (k : ℕ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
        2 * γ * δ / (1 - γ) ^ 2 := by
  have h := (optimalValue_sub_policyValue_multiStepPI_le hM hγ0 hγ1 le_rfl hJ
    (greedy_step hμ)).2.1 k s
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hJ 0 s)
  have h1γ : 0 < 1 - γ := by linarith
  have hk : 0 ≤ γ ^ k := pow_nonneg hγ0 k
  have e : (1 - γ ^ (1 * k)) * (2 * γ ^ 1 * δ + 0) / ((1 - γ) * (1 - γ ^ 1)) =
      (1 - γ ^ k) * (2 * γ * δ / (1 - γ) ^ 2) := by
    rw [one_mul, pow_one, add_zero, mul_div_assoc, sq]
  rw [e, one_mul] at h
  have : (1 - γ ^ k) * (2 * γ * δ / (1 - γ) ^ 2) ≤ 2 * γ * δ / (1 - γ) ^ 2 :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

end DepthOne

/-! ### Depth `2` finds the optimal policy where depth `1` does not -/

-- State `0`: action `false` stays, action `true` moves to `1`. State `1`: action `false` moves
-- to `0`, action `true` moves to `2`. State `2` is absorbing.
private def next (s : Fin 3) (a : Bool) : Fin 3 :=
  if s = 2 then 2 else if a then s + 1 else 0

-- Staying in state `0` pays `1/10`, state `2` pays `1`, everything else pays `0`.
private noncomputable def M3 : MDP (Fin 3) Bool ℝ :=
  ⟨fun s a => if s = 2 then 1 else if s = 0 ∧ a = false then 1 / 10 else 0,
    fun s a s' => if s' = next s a then 1 else 0⟩

private theorem M3_stochastic : M3.Stochastic :=
  ⟨fun s a s' => by simp only [M3]; split_ifs <;> norm_num, fun s a => by simp [M3]⟩

private theorem M3_reward (s : Fin 3) (a : Bool) :
    M3.reward s a = if s = 2 then 1 else if s = 0 ∧ a = false then 1 / 10 else 0 := rfl

private theorem hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num

private theorem hγ1 : (1 / 2 : ℝ) < 1 := by norm_num

private theorem qValue_M3 (V : Fin 3 → ℝ) (s : Fin 3) (a : Bool) :
    qValue M3 (1 / 2) V s a = M3.reward s a + 1 / 2 * V (next s a) := by
  simp [qValue, M3]

-- A value of the Bellman operator, from an upper bound on all actions attained by one.
private theorem bellman_M3_eq {V : Fin 3 → ℝ} {s : Fin 3} {x : ℝ}
    (hle : ∀ a, qValue M3 (1 / 2) V s a ≤ x) (a₀ : Bool) (h₀ : qValue M3 (1 / 2) V s a₀ = x) :
    bellman M3 (1 / 2) V s = x :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => hle a) (h₀ ▸ Finset.le_sup' _ (Finset.mem_univ a₀))

private theorem le_bellman_M3 (V : Fin 3 → ℝ) (s : Fin 3) (a : Bool) :
    qValue M3 (1 / 2) V s a ≤ bellman M3 (1 / 2) V s :=
  Finset.le_sup' _ (Finset.mem_univ a)

-- The policy that always plays `false`.
private def π₀ : Fin 3 → Bool := fun _ => false

-- The value of `π₀` is `V₀ = (1/5, 1/10, 2)`.
private theorem policyValue_false :
    policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₀ = ![1 / 5, 1 / 10, 2] := by
  refine (eq_policyValue_of_policyBellman_eq M3_stochastic hγ0 hγ1 _ ?_).symm
  funext s
  fin_cases s <;> (simp only [policyBellman, qValue_M3]; simp [π₀, M3_reward, next]) <;> norm_num

-- The optimal value is `V* = (1/2, 1, 2)`.
private theorem optimalValue_M3 :
    optimalValue M3 (1 / 2) M3_stochastic hγ0 hγ1 = ![1 / 2, 1, 2] := by
  refine (eq_optimalValue_of_bellman_eq M3_stochastic hγ0 hγ1 ?_).symm
  funext s
  refine bellman_M3_eq (fun a => ?_) true ?_
  · fin_cases s <;> cases a <;> (simp only [qValue_M3]; simp [M3_reward, next]) <;> norm_num
  · fin_cases s <;> (simp only [qValue_M3]; simp [M3_reward, next]); norm_num

-- Test section: every policy greedy for `V₀` (depth `1`) keeps `false` in state `0`, where it
-- is worth `1/5 < 1/2 = V*(0)`.
example (π₁ : Fin 3 → Bool)
    (h : policyBellman M3 (1 / 2) π₁ (policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₀) =
      bellman M3 (1 / 2) (policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₀)) :
    π₁ 0 = false ∧ policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₁ 0 = 1 / 5 ∧
      policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₁ 0 <
        optimalValue M3 (1 / 2) M3_stochastic hγ0 hγ1 0 := by
  rw [policyValue_false] at h
  have h0 : π₁ 0 = false := by
    by_contra hne
    have ht : π₁ 0 = true := by simpa using hne
    have e := congrFun h 0
    have hb := le_bellman_M3 ![1 / 5, 1 / 10, 2] 0 false
    rw [← e] at hb
    simp only [policyBellman, qValue_M3] at hb
    simp [M3_reward, next, ht] at hb
    norm_num at hb
  have hv := congrFun (policyBellman_policyValue M3_stochastic hγ0 hγ1 π₁) 0
  simp only [policyBellman, qValue_M3, h0, M3_reward] at hv
  have hv' : policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₁ 0 = 1 / 5 := by
    generalize policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₁ = V at hv ⊢
    simp [next] at hv
    linarith
  refine ⟨h0, hv', ?_⟩
  rw [hv', optimalValue_M3]
  norm_num

-- Test section: every policy greedy for `T V₀` (depth `2`) is optimal.
example (π₂ : Fin 3 → Bool)
    (h : policyBellman M3 (1 / 2) π₂
        (valueIteration M3 (1 / 2) 1 (policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₀)) =
      bellman M3 (1 / 2)
        (valueIteration M3 (1 / 2) 1 (policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₀))) :
    policyValue M3 (1 / 2) M3_stochastic hγ0 hγ1 π₂ =
      optimalValue M3 (1 / 2) M3_stochastic hγ0 hγ1 := by
  rw [policyValue_false] at h
  set W := valueIteration M3 (1 / 2) 1 ![1 / 5, 1 / 10, 2]
  have hW : W = bellman M3 (1 / 2) ![1 / 5, 1 / 10, 2] := rfl
  have hW0 : W 0 = 1 / 5 := by
    rw [hW]
    refine bellman_M3_eq (fun a => ?_) false ?_
    · cases a <;> (simp only [qValue_M3]; simp [M3_reward, next]) <;> norm_num
    · simp only [qValue_M3]; simp [M3_reward, next]; norm_num
  have hW1 : 1 ≤ W 1 := by
    have := le_bellman_M3 ![1 / 5, 1 / 10, 2] 1 true
    rw [← hW, qValue_M3] at this
    simp [M3_reward, next] at this
    linarith
  have hW2 : 2 ≤ W 2 := by
    have := le_bellman_M3 ![1 / 5, 1 / 10, 2] 2 true
    rw [← hW, qValue_M3] at this
    simp [M3_reward, next] at this
    linarith
  have h0 : π₂ 0 = true := by
    by_contra hne
    have hf : π₂ 0 = false := by simpa using hne
    have e := congrFun h 0
    have hb := le_bellman_M3 W 0 true
    rw [← e] at hb
    simp only [policyBellman, qValue_M3] at hb
    simp [M3_reward, next, hf] at hb
    linarith
  have h1 : π₂ 1 = true := by
    by_contra hne
    have hf : π₂ 1 = false := by simpa using hne
    have e := congrFun h 1
    have hb := le_bellman_M3 W 1 true
    rw [← e] at hb
    simp only [policyBellman, qValue_M3] at hb
    simp [M3_reward, next, hf] at hb
    linarith
  rw [optimalValue_M3]
  refine (eq_policyValue_of_policyBellman_eq M3_stochastic hγ0 hγ1 _ ?_).symm
  funext s
  fin_cases s
  · simp only [policyBellman, qValue_M3]; simp [M3_reward, next, h0]
  · simp only [policyBellman, qValue_M3]; simp [M3_reward, next, h1]
  · cases h2 : π₂ 2 <;> (simp only [policyBellman, qValue_M3]; simp [M3_reward, next, h2]) <;>
      norm_num

/-! ### Geometric depth -/

section Kappa

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- Test section: for `κ = 0`, `T_κ` is the Bellman optimality operator.
example (W : S → ℝ) : kappaBellman M γ hM hγ0 hγ1 le_rfl zero_le_one W = bellman M γ W := by
  refine (eq_optimalValue_of_bellman_eq (M := kappaMDP M γ 0 W) (γ := 0 * γ) hM
    (by simp) (by simp) ?_).symm
  funext s
  simp only [bellman]
  congr 1
  funext a
  simp [qValue, kappaMDP]

-- Test section: for `κ = 1`, `T_κ W = V*` for every `W`, and a policy greedy for the process
-- built from `V^π` is optimal.
example (W : S → ℝ) :
    kappaBellman M γ hM hγ0 hγ1 zero_le_one le_rfl W = optimalValue M γ hM hγ0 hγ1 := by
  have h := (kappaGreedy_policyImprovement hM hγ0 hγ1 zero_le_one le_rfl).1 W
    (optimalValue M γ hM hγ0 hγ1)
  rw [(kappaGreedy_policyImprovement hM hγ0 hγ1 zero_le_one le_rfl).2.1] at h
  simpa using h

example (π π' : S → A)
    (h : policyBellman (kappaMDP M γ 1 (policyValue M γ hM hγ0 hγ1 π)) (1 * γ) π'
        (kappaBellman M γ hM hγ0 hγ1 zero_le_one le_rfl (policyValue M γ hM hγ0 hγ1 π)) =
      bellman (kappaMDP M γ 1 (policyValue M γ hM hγ0 hγ1 π)) (1 * γ)
        (kappaBellman M γ hM hγ0 hγ1 zero_le_one le_rfl (policyValue M γ hM hγ0 hγ1 π))) :
    policyValue M γ hM hγ0 hγ1 π' = optimalValue M γ hM hγ0 hγ1 := by
  have h3 := ((kappaGreedy_policyImprovement hM hγ0 hγ1 zero_le_one le_rfl).2.2 π π' h).2.2
  rw [show (1 : ℝ) - 1 = 0 by norm_num, mul_zero, zero_div, zero_mul] at h3
  exact (dist_le_zero.1 h3).symm

end Kappa

end CSLibExtTest.Algorithms.Lean.MDP.MultiStepGreedyPolicyIteration
