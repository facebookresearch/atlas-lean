/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.WeightedMaxNormBounds
import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound
import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath

/-!
# Tests for approximate dynamic programming in a weighted maximum norm

* A discounted process is the case `p = γ P`, `ξ = 1`, `β = γ` (`MDP.toSSP`): the one-step
  bound gives the sup-norm bound for a greedy policy, the value iteration part gives the
  finite-time bound of approximate value iteration with greedy policies, and the policy iteration
  part gives the asymptotic bound `2 γ δ / (1 - γ) ^ 2` of approximate policy iteration.
* An undiscounted shortest path problem with two states, `ξ = (3, 2)` and `β = 2/3`: in state `0`
  one action stays with probability `1/2` and moves to state `1` with probability `1/4`, with
  reward `-1`, and the other stops at once with reward `-4`; in state `1` both actions stay with
  probability `1/2`, with reward `-1`. The optimal value is `(-3, -2)`. The estimate `(-6, -4)`
  makes the greedy rule stop in state `0`; its value is `(-4, -2)`. The bound gives a loss of at
  most `4` in the weighted norm; the loss is `1/3`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.WeightedMaxNormBounds

open Cslib.Algorithms.Lean.MarkovDecision Filter
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

section Discounted

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [DecidableEq S] in
theorem bellman_toSSP (V : S → ℝ) : bellman (M.toSSP γ) 1 V = bellman M γ V := by
  funext s
  simp only [bellman]
  congr 1
  funext a
  simp only [qValue, MDP.toSSP, one_mul, Finset.mul_sum, mul_assoc]

include hM hγ0 in
omit [DecidableEq S] [Fintype A] [Nonempty A] in
theorem toSSP_hypotheses :
    (∀ s a y, 0 ≤ (M.toSSP γ).prob s a y) ∧
      ∀ s a, ∑ y, (M.toSSP γ).prob s a y * (fun _ : S => (1 : ℝ)) y ≤ γ * 1 := by
  refine ⟨fun s a y => mul_nonneg hγ0 (hM.1 s a y), fun s a => le_of_eq ?_⟩
  simp only [MDP.toSSP, mul_one, ← Finset.mul_sum, hM.2 s a]

omit [Fintype S] [DecidableEq S] in
theorem weightedMaxNorm_one_sub_self (V : S → ℝ) :
    weightedMaxNorm (fun _ => (1 : ℝ)) (V - V) = 0 := by
  simp [weightedMaxNorm]

include hM hγ0 hγ1

-- The one-step bound gives the sup-norm bound for a greedy policy.
example [Nonempty S] (W : S → ℝ) (π : S → A)
    (hgreedy : policyBellman M γ π W = bellman M γ W) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
      2 * γ / (1 - γ) * dist (optimalValue M γ hM hγ0 hγ1) W := by
  have h := weightedMaxNorm_sub_le_of_greedy (toSSP_hypotheses hM hγ0).1
    (fun _ => zero_lt_one) (toSSP_hypotheses hM hγ0).2 hγ1 (ε' := 0)
    (Vs := optimalValue M γ hM hγ0 hγ1) (Vπ := policyValue M γ hM hγ0 hγ1 π) (J := W)
    (by rw [bellman_toSSP]; exact bellman_optimalValue hM hγ0 hγ1)
    (by rw [policyBellman_toSSP]; exact policyBellman_policyValue hM hγ0 hγ1 π)
    (by rw [bellman_toSSP, policyBellman_toSSP, hgreedy, weightedMaxNorm_one_sub_self])
  rw [weightedMaxNorm_one_eq_norm, weightedMaxNorm_one_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, add_zero] at h
  calc _ ≤ 2 * γ * dist (optimalValue M γ hM hγ0 hγ1) W / (1 - γ) := h
    _ = _ := by ring

-- The value iteration part gives the finite-time bound of approximate value iteration.
example {V : ℕ → S → ℝ} {π : ℕ → S → A} {ε : ℝ}
    (hstep : ∀ n, dist (bellman M γ (V n)) (V (n + 1)) ≤ ε)
    (hgreedy : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) (n : ℕ) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π n)) ≤
      2 * γ / (1 - γ) * (γ ^ n * dist (optimalValue M γ hM hγ0 hγ1) (V 0) +
        (1 - γ ^ n) * (ε / (1 - γ))) := by
  have h := ((weightedMaxNorm_approximateDynamicProgramming_le (toSSP_hypotheses hM hγ0).1
    (fun _ => zero_lt_one) (toSSP_hypotheses hM hγ0).2 (ε := ε) (ε' := 0) hγ0 hγ1
    (Vs := optimalValue M γ hM hγ0 hγ1)
    (by rw [bellman_toSSP]; exact bellman_optimalValue hM hγ0 hγ1)).1 V
    (fun k => policyValue M γ hM hγ0 hγ1 (π k)) π
    (fun k => by rw [policyBellman_toSSP]; exact policyBellman_policyValue hM hγ0 hγ1 (π k))
    (fun k => by
      rw [bellman_toSSP, weightedMaxNorm_one_eq_norm, ← dist_eq_norm, dist_comm]
      exact hstep k)
    (fun k => by
      rw [bellman_toSSP, policyBellman_toSSP, hgreedy, weightedMaxNorm_one_sub_self])).1 n
  rw [weightedMaxNorm_one_eq_norm, weightedMaxNorm_one_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    add_zero] at h
  calc _ ≤ _ := h
    _ = _ := by ring

-- The policy iteration part gives the asymptotic bound of approximate policy iteration.
example [Nonempty S] {μ : ℕ → S → A} {J : ℕ → S → ℝ} {δ : ℝ}
    (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) :
    limsup (fun k => dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ k)))
      atTop ≤ 2 * γ * δ / (1 - γ) ^ 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hJ 0 (Classical.arbitrary S))
  have h := ((weightedMaxNorm_approximateDynamicProgramming_le (toSSP_hypotheses hM hγ0).1
    (fun _ => zero_lt_one) (toSSP_hypotheses hM hγ0).2 (ε := δ) (ε' := 0) hγ0 hγ1
    (Vs := optimalValue M γ hM hγ0 hγ1)
    (by rw [bellman_toSSP]; exact bellman_optimalValue hM hγ0 hγ1)).2 J
    (fun k => policyValue M γ hM hγ0 hγ1 (μ k)) μ
    (fun k => by rw [policyBellman_toSSP]; exact policyBellman_policyValue hM hγ0 hγ1 (μ k))
    (fun k => weightedMaxNorm_le (fun _ => zero_lt_one) hδ fun s => by
      simpa using hJ k s)
    (fun k => by rw [bellman_toSSP, policyBellman_toSSP, hμ, weightedMaxNorm_one_sub_self])).2
  have heq : (fun k => weightedMaxNorm (fun _ => (1 : ℝ))
      (optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (μ k))) =
      fun k => dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ k)) :=
    funext fun k => by rw [weightedMaxNorm_one_eq_norm, dist_eq_norm]
  rwa [heq, add_zero] at h

end Discounted

section ShortestPath

/-- A shortest path problem with two states: in state `0`, the action `true` stays with
probability `1/2` and moves to state `1` with probability `1/4`, with reward `-1`, and the action
`false` stops at once with reward `-4`; in state `1` both actions stay with probability `1/2`,
with reward `-1`. -/
noncomputable def ssp : MDP (Fin 2) Bool ℝ where
  reward s a := if s = 0 ∧ a = false then -4 else -1
  prob s a y := if s = 0 then (if a then (if y = 0 then 1 / 2 else 1 / 4) else 0)
    else (if y = 1 then 1 / 2 else 0)

/-- The weights `ξ = (3, 2)`, the largest expected numbers of stages before termination. -/
noncomputable def ξ : Fin 2 → ℝ := ![3, 2]

theorem ssp_prob_nonneg : ∀ s a y, 0 ≤ ssp.prob s a y := by
  intro s a y
  fin_cases s <;> fin_cases y <;> cases a <;> simp [ssp]

theorem ξ_pos : ∀ s, 0 < ξ s := by
  intro s
  fin_cases s <;> simp [ξ]

theorem ssp_contraction : ∀ s a, ∑ y, ssp.prob s a y * ξ y ≤ 2 / 3 * ξ s := by
  intro s a
  fin_cases s <;> cases a <;> simp [ssp, ξ, Fin.sum_univ_two] <;> norm_num

theorem bellman_bool (M : MDP (Fin 2) Bool ℝ) (V : Fin 2 → ℝ) (s : Fin 2) :
    bellman M 1 V s = max (qValue M 1 V s true) (qValue M 1 V s false) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ => by cases a <;> simp
  · exact max_le (Finset.le_sup' (qValue M 1 V s) (Finset.mem_univ true))
      (Finset.le_sup' (qValue M 1 V s) (Finset.mem_univ false))

/-- The optimal value `(-3, -2)`. -/
noncomputable def optimal : Fin 2 → ℝ := ![-3, -2]

/-- The estimate `(-6, -4)`. -/
noncomputable def estimate : Fin 2 → ℝ := ![-6, -4]

/-- The rule that stops in state `0`. -/
def stop : Fin 2 → Bool := fun s => if s = 0 then false else true

/-- The value `(-4, -2)` of the rule that stops in state `0`. -/
noncomputable def stopValue : Fin 2 → ℝ := ![-4, -2]

theorem bellman_optimal : bellman ssp 1 optimal = optimal := by
  funext s
  rw [bellman_bool]
  fin_cases s <;> simp [qValue, ssp, optimal, Fin.sum_univ_two] <;> norm_num

theorem policyBellman_stopValue : policyBellman ssp 1 stop stopValue = stopValue := by
  funext s
  fin_cases s <;> simp [policyBellman, qValue, ssp, stop, stopValue]
  norm_num

theorem stop_greedy : bellman ssp 1 estimate = policyBellman ssp 1 stop estimate := by
  funext s
  rw [bellman_bool]
  fin_cases s <;> simp [policyBellman, qValue, ssp, stop, estimate, Fin.sum_univ_two]
  norm_num

-- The bound: a loss of at most `4` in the weighted norm.
example : weightedMaxNorm ξ (optimal - stopValue) ≤ 4 := by
  have hJ : weightedMaxNorm ξ (optimal - estimate) ≤ 1 :=
    weightedMaxNorm_le ξ_pos zero_le_one fun s => by
      fin_cases s <;> simp [optimal, estimate, ξ] <;> norm_num
  have h := weightedMaxNorm_sub_le_of_greedy ssp_prob_nonneg ξ_pos ssp_contraction
    (by norm_num) (ε' := 0) bellman_optimal policyBellman_stopValue
    (by rw [stop_greedy, sub_self]; simp [weightedMaxNorm])
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

-- The loss: `1/3` in the weighted norm.
example : weightedMaxNorm ξ (optimal - stopValue) = 1 / 3 := by
  refine le_antisymm (weightedMaxNorm_le ξ_pos (by norm_num) fun s => ?_) ?_
  · fin_cases s <;> simp [optimal, stopValue, ξ]
    norm_num
  · have h := div_le_weightedMaxNorm ξ (optimal - stopValue) 0
    have h0 : |(optimal - stopValue) 0| / ξ 0 = 1 / 3 := by
      simp [optimal, stopValue, ξ]
      norm_num
    linarith

end ShortestPath

end CSLibExtTest.Algorithms.Lean.MDP.WeightedMaxNormBounds
