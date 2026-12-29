/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIterationComponentwise

/-!
# Tests for the componentwise bounds for approximate value iteration

* At discount `0` every coefficient of item 1 vanishes for `n ≥ 1` and the tail for every `n`, so
  a policy greedy for any function is optimal.
* At `n = 0` item 1 reads `V* - V^{π₀} ≤ (I - γ P^{π₀})⁻¹ γ (P^{π*} + P^{π₀}) |V* - V₀|`.
* At `n = 1`, for arbitrary greedy policies and errors, item 1 reads
  `V* - V^{π₁} ≤ (I - γ P^{π₁})⁻¹ (γ (P^{π*} + P^{π₁}) |ε₀| + E)` with the initial term
  `E = γ² ((P^{π*})² + P^{π₁} P^{π₀}) |V* - V₀|`, with the product `P^{π₁} P^{π₀}` in that
  order. The matrices need not commute, so this fixes the order of the transition products.
* For exact value iteration (`V (n + 1) = T (V n)`, so every `ε k = 0`), item 2 gives
  `limsup (V* - V^{πₙ}) ≤ 0` at every state for the greedy policies.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximateValueIterationComponentwise

open Cslib.Algorithms.Lean.MarkovDecision Matrix Filter

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}

/-- At discount `0`, a policy greedy for any function is optimal. -/
example (hM : M.Stochastic) (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M 0 (π n) (V n) = bellman M 0 (V n)) (πstar : S → A)
    (hstar : policyBellman M 0 πstar (optimalValue M 0 hM le_rfl zero_lt_one) =
      bellman M 0 (optimalValue M 0 hM le_rfl zero_lt_one)) (n : ℕ) :
    optimalValue M 0 hM le_rfl zero_lt_one - policyValue M 0 hM le_rfl zero_lt_one (π n) ≤ 0 := by
  have h := (optimalValue_sub_policyValue_le_abs_approxError hM le_rfl zero_lt_one V π hπ πstar
    hstar).1 n
  have hsum : ∀ f : ℕ → S → ℝ, ∑ k ∈ Finset.range n, (0 : ℝ) ^ (n - k) • f k = 0 := fun f =>
    Finset.sum_eq_zero fun k hk => by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hk)), zero_smul]
  rw [hsum] at h
  simpa using h

/-- At `n = 0`, item 1 bounds the loss of `π 0` by the initial error alone. -/
example (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) (πstar : S → A)
    (hstar : policyBellman M γ πstar (optimalValue M γ hM hγ0 hγ1) =
      bellman M γ (optimalValue M γ hM hγ0 hγ1)) :
    optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π 0) ≤
      (1 - γ • transitionMatrix M (π 0))⁻¹ *ᵥ
        (γ • ((transitionMatrix M πstar + transitionMatrix M (π 0)) *ᵥ
          |optimalValue M γ hM hγ0 hγ1 - V 0|)) := by
  have h := (optimalValue_sub_policyValue_le_abs_approxError hM hγ0 hγ1 V π hπ πstar hstar).1 0
  simpa using h

/-- At `n = 1`, item 1 has the error term `γ (P^{π*} + P^{π₁}) |ε₀|` and the initial term
`γ² ((P^{π*})² + P^{π₁} P^{π₀}) |V* - V₀|`, with the transition products in this order. -/
example (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) (πstar : S → A)
    (hstar : policyBellman M γ πstar (optimalValue M γ hM hγ0 hγ1) =
      bellman M γ (optimalValue M γ hM hγ0 hγ1)) :
    optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π 1) ≤
      (1 - γ • transitionMatrix M (π 1))⁻¹ *ᵥ
        (γ • ((transitionMatrix M πstar + transitionMatrix M (π 1)) *ᵥ
            |bellman M γ (V 0) - V 1|) +
          γ ^ 2 • ((transitionMatrix M πstar ^ 2 +
              transitionMatrix M (π 1) * transitionMatrix M (π 0)) *ᵥ
            |optimalValue M γ hM hγ0 hγ1 - V 0|)) := by
  have h := (optimalValue_sub_policyValue_le_abs_approxError hM hγ0 hγ1 V π hπ πstar hstar).1 1
  simpa [List.range_succ] using h

/-- For exact value iteration, the greedy policies are asymptotically optimal at every state. -/
example (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V₀ : S → ℝ) (s : S) :
    limsup (fun n => ((optimalValue M γ hM hγ0 hγ1 -
      policyValue M γ hM hγ0 hγ1 (greedy M γ (valueIteration M γ n V₀))) s : EReal)) atTop ≤ 0 := by
  have hε : ∀ k, bellman M γ (valueIteration M γ k V₀) - valueIteration M γ (k + 1) V₀ = 0 :=
    fun k => by rw [valueIteration, valueIteration, Function.iterate_succ_apply', sub_self]
  have h := (optimalValue_sub_policyValue_le_abs_approxError hM hγ0 hγ1
    (fun n => valueIteration M γ n V₀) (fun n => greedy M γ (valueIteration M γ n V₀))
    (fun n => policyBellman_greedy _) (greedy M γ (optimalValue M γ hM hγ0 hγ1))
    (policyBellman_greedy _)).2 s
  simpa only [hε, abs_zero, mulVec_zero, smul_zero, Finset.sum_const_zero, Pi.zero_apply,
    EReal.coe_zero, limsup_const] using h

end CSLibExtTest.Algorithms.Lean.MDP.ApproximateValueIterationComponentwise
