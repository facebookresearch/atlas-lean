/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ValueIterationBounds
import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound
import MathlibExt.Probability.FiniteTransport
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for two-sided bounds in value iteration and elimination of actions

* One state with two actions paying `2` and `1`, `γ = 1/2`, `W = 0`: the residual is the constant
  `2`, the two bounds coincide and give `V* = 4`, the action paying `1` is eliminated, and the
  policy that plays the other action is the only optimal policy.
* Two states, two actions, every transition law `(1/2, 1/2)`, reward `1` for the action `true` in
  state `0` and `0` otherwise, `γ = 1/2`: all rows coincide, so `α = 0` and every policy greedy
  for `W 1` is optimal, although `V* - W (n + 1) = (1/2) ^ (n + 1)` in both states.
* The bound `γ ^ n` for greedy policies of value iteration follows from the second theorem with
  `α = 1`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ValueIterationBounds

open Cslib.Algorithms.Lean.MarkovDecision MathlibExt.Probability.MarkovMixing

/-- The maximum over the two actions. -/
theorem sup'_bool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _)))

/-! ### One state: exact bounds and elimination -/

/-- One state; the action `true` pays `2`, the action `false` pays `1`. -/
noncomputable def single : MDP Unit Bool ℝ := ⟨fun _ a => if a then 2 else 1, fun _ _ _ => 1⟩

theorem single_stochastic : single.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [single]⟩

theorem bellman_single_zero : bellman single (1 / 2) (fun _ => 0) = fun _ => 2 := by
  funext s
  simp [bellman, qValue, single]

/-- The bounds coincide: `V* = V^π = 4` for the policy `π` that plays `true`; the action `false`
is eliminated, and `π` is the only optimal policy. -/
example :
    optimalValue single (1 / 2) single_stochastic (by norm_num) (by norm_num) () = 4 ∧
    policyValue single (1 / 2) single_stochastic (by norm_num) (by norm_num) (fun _ => true) () =
      4 ∧
    qValue single (1 / 2) (optimalValue single (1 / 2) single_stochastic (by norm_num)
      (by norm_num)) () false <
        optimalValue single (1 / 2) single_stochastic (by norm_num) (by norm_num) () ∧
    ∀ π' : Unit → Bool, policyValue single (1 / 2) single_stochastic (by norm_num) (by norm_num)
      π' = optimalValue single (1 / 2) single_stochastic (by norm_num) (by norm_num) →
        π' = fun _ => true := by
  have he : ∀ s, (2 : ℝ) ≤ bellman single (1 / 2) (fun _ => 0) s - 0 ∧
      bellman single (1 / 2) (fun _ => 0) s - 0 ≤ 2 := fun s => by
    rw [bellman_single_zero]; norm_num
  obtain ⟨h1, h2, h3⟩ := optimalValue_bounds_of_residual single_stochastic (by norm_num)
    (by norm_num) (fun _ => 0) he
  have hπ : policyBellman single (1 / 2) (fun _ => true) (fun _ => 0) =
      bellman single (1 / 2) (fun _ => 0) := by
    rw [bellman_single_zero]; funext s; simp [policyBellman, qValue, single]
  obtain ⟨l1, l2, l3, -, -⟩ := h1 _ hπ ()
  rw [bellman_single_zero] at l1 l3
  have hq : ∀ a, a ≠ (fun _ : Unit => true) () → qValue single (1 / 2) (fun _ => 0) () a <
      bellman single (1 / 2) (fun _ => 0) () - 1 / 2 * (2 - 2) / (1 - 1 / 2) := fun a ha => by
    rw [bellman_single_zero]
    cases a
    · simp [qValue, single]
    · exact absurd rfl ha
  refine ⟨by linarith, by linarith, h2 () false (hq false (by simp)), ?_⟩
  exact (h3 _ fun s a ha => hq a ha).2

/-! ### Two states: rows that coincide -/

/-- Two states, two actions, every transition law `(1/2, 1/2)`; the action `true` pays `1` in
state `0`, and every other reward is `0`. -/
noncomputable def coin : MDP (Fin 2) Bool ℝ :=
  ⟨fun s a => if s = 0 ∧ a = true then 1 else 0, fun _ _ _ => 1 / 2⟩

theorem coin_stochastic : coin.Stochastic :=
  ⟨fun _ _ _ => by norm_num [coin], fun _ _ => by norm_num [coin]⟩

theorem optimalValue_coin :
    optimalValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num) = ![3 / 2, 1 / 2] :=
  (eq_optimalValue_of_bellman_eq _ _ _ (funext fun s => by
    fin_cases s <;> norm_num [bellman, sup'_bool, qValue, coin, Fin.sum_univ_two])).symm

/-- Value iteration from `0` converges at the rate `γ = 1/2` exactly. -/
theorem valueIteration_coin (n : ℕ) :
    valueIteration coin (1 / 2) (n + 1) (fun _ => 0) =
      ![3 / 2 - (1 / 2) ^ (n + 1), 1 / 2 - (1 / 2) ^ (n + 1)] := by
  induction n with
  | zero =>
      funext s
      fin_cases s <;> norm_num [valueIteration, bellman, sup'_bool, qValue, coin]
  | succ n ih =>
      rw [valueIteration, Function.iterate_succ_apply', ← valueIteration, ih]
      funext s
      fin_cases s <;> norm_num [bellman, sup'_bool, qValue, coin, Fin.sum_univ_two] <;> ring

/-- The values are still `(1/2) ^ (n + 1)` away from `V*`, but every policy greedy for `W 1` is
optimal, since all rows coincide (`α = 0`). -/
example (n : ℕ) (s : Fin 2) :
    optimalValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num) s -
      valueIteration coin (1 / 2) (n + 1) (fun _ => 0) s = (1 / 2) ^ (n + 1) ∧
    ∀ π : Fin 2 → Bool, policyBellman coin (1 / 2) π (valueIteration coin (1 / 2) 1 fun _ => 0) =
        bellman coin (1 / 2) (valueIteration coin (1 / 2) 1 fun _ => 0) →
      policyValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num) π s =
        optimalValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num) s := by
  refine ⟨?_, fun π hπ => ?_⟩
  · rw [optimalValue_coin, valueIteration_coin]
    fin_cases s <;> simp
  · have hα : ∀ s a s' a', s ≠ s' → tvDist (coin.prob s a) (coin.prob s' a') ≤ 0 :=
      fun _ _ _ _ _ => by simp [tvDist, coin]
    have h := ((valueIteration_residual_bounds coin_stochastic (γ := 1 / 2) (by norm_num)
      (by norm_num) (fun _ => 0) 1).2.2 0 hα).2 π hπ s
    simp only [mul_zero, pow_one, zero_mul, mul_zero] at h
    linarith [h.1, h.2]

/-! ### The bound for greedy policies of value iteration, with `α = 1` -/

/-- With `α = 1`, the second theorem gives the bound
`2 γ (‖V - T V‖ γ ^ n / (1 - γ)) / (1 - γ)`, and improves it by the factor `1 - γ`. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V : S → ℝ) (n : ℕ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (greedy M γ (valueIteration M γ n V)) s ≤
      2 * γ * (dist V (bellman M γ V) * γ ^ n / (1 - γ)) / (1 - γ) := by
  have : Nonempty S := ⟨s⟩
  have h1γ : 0 < 1 - γ := by linarith
  have hα : ∀ s a s' a', s ≠ s' → tvDist (M.prob s a) (M.prob s' a') ≤ 1 := fun s a s' a' _ =>
    MathlibExt.Probability.FiniteTransport.tvDist_le_one ⟨hM.1 s a, hM.2 s a⟩
      ⟨hM.1 s' a', hM.2 s' a'⟩
  have h := ((valueIteration_residual_bounds hM hγ0 hγ1 V n).2.2 1 hα).2 _
    (policyBellman_greedy _) s
  set d := dist V (bellman M γ V)
  set e0 : S → ℝ := fun s => valueIteration M γ (0 + 1) V s - valueIteration M γ 0 V s
  have he0 : ∀ s, |e0 s| ≤ d := fun s => by
    have hs := dist_le_pi_dist V (bellman M γ V) s
    rw [Real.dist_eq, abs_sub_comm] at hs
    simpa [e0, valueIteration] using hs
  have hsp : (⨆ s, e0 s) - ⨅ s, e0 s ≤ 2 * d := by
    have h1 : (⨆ s, e0 s) ≤ d := ciSup_le fun s => (le_abs_self _).trans (he0 s)
    have h2 : -d ≤ ⨅ s, e0 s := le_ciInf fun s => by linarith [neg_abs_le (e0 s), he0 s]
    linarith
  have hd : 0 ≤ d := dist_nonneg
  have hpow : 0 ≤ γ ^ n := pow_nonneg hγ0 n
  simp only [mul_one] at h
  calc optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (greedy M γ (valueIteration M γ n V)) s
      ≤ γ / (1 - γ) * (γ ^ n * ((⨆ s, e0 s) - ⨅ s, e0 s)) := h.2
    _ ≤ γ / (1 - γ) * (γ ^ n * (2 * d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp hpow)
          (div_nonneg hγ0 h1γ.le)
    _ ≤ 2 * γ * (d * γ ^ n / (1 - γ)) / (1 - γ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1γ]
        have : γ * (γ ^ n * (2 * d)) * (1 - γ) ≤ γ * (γ ^ n * (2 * d)) :=
          mul_le_of_le_one_right (by positivity) (by linarith)
        calc γ * (γ ^ n * (2 * d)) ≤ γ * (γ ^ n * (2 * d)) / (1 - γ) := by
              rw [le_div_iff₀ h1γ]; exact this
          _ = 2 * γ * (d * γ ^ n / (1 - γ)) := by ring

end CSLibExtTest.Algorithms.Lean.MDP.ValueIterationBounds
