/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.LambdaPolicyIteration
import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for λ-policy iteration

* `λ = 0` is value iteration, and the convergence of value iteration (`tendsto_valueIteration`)
  follows from the bound from every start.
* `λ = 1` is policy iteration: the next estimate is the value of the greedy policy, and from some
  index on it is the optimal value.
* One state and one action with reward `1`, `γ = 1/2` and `λ = 1/2`: the optimal value is `2`, one
  step from `0` gives `4/3`, and `|4/3 - 2| = (1/3) |0 - 2|` with `β = 1/3`, so the factor `β` is
  attained.
* The loss of the policies, from `dist_optimalValue_policyValue_le_of_greedy` and the bound from
  every start.
-/

open Filter Topology Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.LambdaPolicyIteration

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-- A constant `c` as in the bound from every start. -/
theorem exists_c (hγ1 : γ < 1) (V₀ : S → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s, V₀ s - bellman M γ V₀ s ≤ (1 - γ) * c := by
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨(∑ s, |V₀ s - bellman M γ V₀ s|) / (1 - γ),
    div_nonneg (sum_nonneg fun s _ ↦ abs_nonneg _) h1γ.le, fun s ↦ ?_⟩
  rw [mul_div_cancel₀ _ h1γ.ne']
  exact (le_abs_self _).trans (single_le_sum (f := fun s ↦ |V₀ s - bellman M γ V₀ s|)
    (fun s _ ↦ abs_nonneg _) (mem_univ s))

/-! ### `λ = 0`: value iteration -/

/-- Value iteration converges, from the bound from every start with `λ = 0`. -/
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V₀ : S → ℝ) :
    Tendsto (fun n ↦ valueIteration M γ n V₀) atTop (𝓝 (optimalValue M γ hM hγ0 hγ1)) := by
  set V : ℕ → S → ℝ := fun k ↦ valueIteration M γ k V₀ with hV
  have hgreedy : ∀ k, policyBellman M γ (greedy M γ (V k)) (V k) = bellman M γ (V k) :=
    fun k ↦ policyBellman_greedy _
  have hstep : ∀ k s, V (k + 1) s = (1 - 0) * policyBellman M γ (greedy M γ (V k)) (V k) s +
      0 * policyBellman M γ (greedy M γ (V k)) (V (k + 1)) s := by
    intro k s
    rw [hgreedy k, sub_zero, one_mul, zero_mul, add_zero]
    simp only [hV, valueIteration, Function.iterate_succ_apply']
  obtain ⟨c, hc0, hc⟩ := exists_c (M := M) hγ1 V₀
  have hbound := fun k ↦ ((lambdaPolicyIteration_bounds hM hγ0 hγ1 le_rfl zero_le_one V
    (fun k ↦ greedy M γ (V k)) hgreedy hstep).2.2 c hc0 hc k).2
  have ht : Tendsto (fun k : ℕ ↦ γ ^ k * (dist V₀ (optimalValue M γ hM hγ0 hγ1) + c)) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const
      (dist V₀ (optimalValue M γ hM hγ0 hγ1) + c)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hbound ht)

/-! ### `λ = 1`: policy iteration -/

/-- With `λ = 1`, each estimate is the value of the policy that produced it, and from some index
on it is the optimal value. -/
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V : ℕ → S → ℝ) (σ : ℕ → S → A)
    (hgreedy : ∀ k, policyBellman M γ (σ k) (V k) = bellman M γ (V k))
    (hstep : ∀ k s, V (k + 1) s =
      (1 - 1) * policyBellman M γ (σ k) (V k) s + 1 * policyBellman M γ (σ k) (V (k + 1)) s) :
    (∀ k, V (k + 1) = policyValue M γ hM hγ0 hγ1 (σ k)) ∧
    ∃ k₀, ∀ k, k₀ ≤ k → V (k + 1) = optimalValue M γ hM hγ0 hγ1 := by
  refine ⟨fun k ↦ eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 (σ k)
    (funext fun s ↦ by simpa using (hstep k s).symm), ?_⟩
  obtain ⟨k₀, hk₀⟩ :=
    lambdaPolicyIteration_eventually hM hγ0 hγ1 zero_le_one le_rfl V σ hgreedy hstep
  refine ⟨k₀, fun k hk ↦ dist_le_zero.1 ?_⟩
  simpa using (hk₀ k hk).2

/-! ### One state: the factor `β` is attained -/

/-- One state, one action, reward `1`. -/
def M₁ : MDP (Fin 1) Unit ℝ := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ 1⟩

theorem M₁_stochastic : M₁.Stochastic := ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [M₁]⟩

theorem optimalValue_M₁ :
    optimalValue M₁ (1 / 2) M₁_stochastic (by norm_num) (by norm_num) = fun _ ↦ 2 := by
  refine (eq_optimalValue_of_bellman_eq M₁_stochastic (by norm_num) (by norm_num) ?_).symm
  funext s
  simp [bellman, qValue, M₁]
  norm_num

/-- One step from `0` gives `4/3`, and the distance to the optimal value shrinks by exactly
`β = 1/3`. -/
example :
    (∀ s, (fun _ ↦ (4 / 3 : ℝ)) s = (1 - 1 / 2) * policyBellman M₁ (1 / 2) (fun _ ↦ ())
      (fun _ ↦ 0) s + 1 / 2 * policyBellman M₁ (1 / 2) (fun _ ↦ ()) (fun _ ↦ 4 / 3) s) ∧
    (1 / 2 : ℝ) * (1 - 1 / 2) / (1 - 1 / 2 * (1 / 2)) = 1 / 3 ∧
    dist (fun _ ↦ (4 / 3 : ℝ)) (optimalValue M₁ (1 / 2) M₁_stochastic (by norm_num) (by norm_num)) =
      1 / 3 * dist (fun _ ↦ (0 : ℝ))
        (optimalValue M₁ (1 / 2) M₁_stochastic (by norm_num) (by norm_num)) := by
  refine ⟨fun s ↦ ?_, by norm_num, ?_⟩
  · simp [policyBellman, qValue, M₁]
    norm_num
  · rw [optimalValue_M₁, dist_pi_const, dist_pi_const, Real.dist_eq, Real.dist_eq]
    norm_num [abs_of_neg]

/-! ### The loss of the policies -/

/-- The loss of the policy `σ k` is at most `2 γ / (1 - γ)` times the bound from every start. -/
example [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (V : ℕ → S → ℝ) (σ : ℕ → S → A)
    (hgreedy : ∀ k, policyBellman M γ (σ k) (V k) = bellman M γ (V k))
    (hstep : ∀ k s, V (k + 1) s =
      (1 - lam) * policyBellman M γ (σ k) (V k) s + lam * policyBellman M γ (σ k) (V (k + 1)) s)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ s, V 0 s - bellman M γ (V 0) s ≤ (1 - γ) * c) (k : ℕ) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (σ k)) ≤
      2 * γ / (1 - γ) * (γ ^ k * (dist (V 0) (optimalValue M γ hM hγ0 hγ1) + c)) := by
  have h1 := dist_optimalValue_policyValue_le_of_greedy hM hγ0 hγ1 (V k) (σ k) (hgreedy k)
  have h2 := ((lambdaPolicyIteration_bounds hM hγ0 hγ1 hl0 hl1 V σ hgreedy hstep).2.2
    c hc0 hc k).2
  rw [dist_comm] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) (by linarith)))

end CSLibExtTest.Algorithms.Lean.MDP.LambdaPolicyIteration
