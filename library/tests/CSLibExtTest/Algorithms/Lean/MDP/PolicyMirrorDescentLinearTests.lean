/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.PolicyMirrorDescentLinear

/-!
# Tests for policy mirror descent with growing steps

One state, two actions with rewards `1` (`true`) and `0` (`false`), `γ = 1/2`, logits `θ 0 = 0`.
The two action values differ by `1` for every policy, so after `k` steps
`π_k(true) = exp (η 0 + ⋯ + η (k - 1)) π_k(false)`, and the loss `V* - V^{π_k}` is exactly
`2 / (1 + exp (η 0 + ⋯ + η (k - 1)))`.

* A constant step `c ≥ 0`: the loss after `k` steps is at least `exp (-c k)`, so it decreases at
  most geometrically, with ratio `exp (-c)`.
* Steps `η j = η₀ 2 ^ j`: the loss after `k` steps is `2 / (1 + exp (η₀ (2 ^ k - 1)))`.
* The first theorem applies with `G = {true}`, and the second with `d = 1` and the steps
  `η₀ 2 ^ j`.
-/

open Finset Real Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  StochasticPolicy

namespace CSLibExtTest.Algorithms.Lean.MDP.PolicyMirrorDescentLinear

/-- One state, two actions with rewards `1` (`true`) and `0` (`false`). -/
noncomputable def M₁ : MDP Unit Bool ℝ := ⟨fun _ b => if b then 1 else 0, fun _ _ _ => 1⟩

theorem M₁_stochastic : M₁.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M₁]⟩

theorem γ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num

theorem γ1 : (1 / 2 : ℝ) < 1 := by norm_num

theorem optimalValue_M₁ : optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 = fun _ => 2 := by
  refine (eq_optimalValue_of_bellman_eq M₁_stochastic γ0 γ1 ?_).symm
  funext s
  apply le_antisymm
  · exact sup'_le _ _ fun b _ => by cases b <;> norm_num [qValue, M₁]
  · calc (2 : ℝ) = qValue M₁ (1 / 2) (fun _ => 2) s true := by norm_num [qValue, M₁]
      _ ≤ _ := le_sup' (qValue M₁ (1 / 2) (fun _ => 2) s) (mem_univ true)

/-- The two action values differ by `1` for every value function. -/
theorem qValue_true_sub_false (V : Unit → ℝ) :
    qValue M₁ (1 / 2) V () true - qValue M₁ (1 / 2) V () false = 1 := by
  simp [qValue, M₁]

/-- The value of a policy is twice its probability of `true`. -/
theorem stochValue_M₁ (p : StochasticPolicy Unit Bool) :
    stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 p = fun _ => 2 * p.prob () true := by
  refine (eq_stochValue M₁_stochastic γ0 γ1 p fun s => ?_).symm
  have h := p.sum_prob ()
  rw [Fintype.sum_bool] at h
  rw [Fintype.sum_bool]
  simp only [qValue, M₁, Fintype.univ_unit, sum_singleton, one_mul, Bool.false_eq_true,
    ↓reduceIte]
  have hf : p.prob s false = 1 - p.prob s true := by linarith
  rw [hf]
  ring

/-- After `k` steps from zero logits, the logits differ by the sum of the steps. -/
theorem logits_sub {η : ℕ → ℝ} {θ : ℕ → Unit → Bool → ℝ} (h0 : θ 0 = 0)
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + η k * stochQValue M₁_stochastic γ0 γ1 (softmax (θ k)) s a) (k : ℕ) :
    θ k () true - θ k () false = ∑ j ∈ range k, η j := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hθ, hθ, sum_range_succ, ← ih]
    have := qValue_true_sub_false (stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ k)))
    simp only [stochQValue]
    linear_combination η k * this

/-- The loss after `k` steps is `2 / (1 + exp (η 0 + ⋯ + η (k - 1)))`. -/
theorem loss_eq {η : ℕ → ℝ} {θ : ℕ → Unit → Bool → ℝ} (h0 : θ 0 = 0)
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + η k * stochQValue M₁_stochastic γ0 γ1 (softmax (θ k)) s a) (k : ℕ) :
    optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 () -
        stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ k)) () =
      2 / (1 + exp (∑ j ∈ range k, η j)) := by
  have hd := logits_sub h0 hθ k
  rw [optimalValue_M₁, stochValue_M₁, softmax_prob, Fintype.sum_bool,
    show θ k () true = θ k () false + ∑ j ∈ range k, η j by linarith, exp_add]
  have h1 := exp_pos (θ k () false)
  have h2 := exp_pos (∑ j ∈ range k, η j)
  field_simp
  ring

/-- With a constant step `c ≥ 0` the loss after `k` steps is at least `exp (-c k)`. -/
example {c : ℝ} (hc : 0 ≤ c) {θ : ℕ → Unit → Bool → ℝ} (h0 : θ 0 = 0)
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + c * stochQValue M₁_stochastic γ0 γ1 (softmax (θ k)) s a) (k : ℕ) :
    exp (-(c * k)) ≤ optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 () -
        stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ k)) () := by
  rw [loss_eq (η := fun _ => c) h0 hθ k]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hx : 1 ≤ exp (k * c) := one_le_exp (by positivity)
  rw [exp_neg, mul_comm c, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  linarith

/-- With the steps `η₀ 2 ^ j` the loss after `k` steps is `2 / (1 + exp (η₀ (2 ^ k - 1)))`. -/
example {η₀ : ℝ} {θ : ℕ → Unit → Bool → ℝ} (h0 : θ 0 = 0)
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + η₀ * 2 ^ k * stochQValue M₁_stochastic γ0 γ1 (softmax (θ k)) s a) (k : ℕ) :
    optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 () -
        stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ k)) () =
      2 / (1 + exp (η₀ * (2 ^ k - 1))) := by
  rw [loss_eq (η := fun j => η₀ * 2 ^ j) h0 hθ k, ← mul_sum,
    geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

/-- The first theorem applies with `G = {true}` and `ε k = log (1 / π_k(true)) / η k`. -/
example {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) {θ : ℕ → Unit → Bool → ℝ}
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + η k * stochQValue M₁_stochastic γ0 γ1 (softmax (θ k)) s a) (k : ℕ) :
    dist (optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1)
        (stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ (k + 1)))) ≤
      1 / 2 * dist (optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1)
        (stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ k))) +
        log (1 / (softmax (θ k)).prob () true) / η k := by
  refine (policyMirrorDescent_dist_le M₁_stochastic γ0 γ1 hη hθ
    (ε := fun k => log (1 / (softmax (θ k)).prob () true) / η k) fun k s => ?_).2.1 k
  refine ⟨{true}, singleton_nonempty _, fun a ha b => ?_, ?_⟩
  · rw [mem_singleton.1 ha]
    have := qValue_true_sub_false (stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ k)))
    cases b <;> simp only [stochQValue] <;> linarith
  · rw [sum_singleton, mul_div_cancel₀ _ (hη k).ne']

/-- The second theorem applies with `d = 1`, the optimal action `true` and the steps `η₀ 2 ^ j`. -/
example {η₀ : ℝ} (hη₀ : 0 < η₀) {θ : ℕ → Unit → Bool → ℝ}
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + η₀ * 2 ^ k * stochQValue M₁_stochastic γ0 γ1 (softmax (θ k)) s a) (K : ℕ) :
    ∑ s : Unit, 1 * (optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 s -
          stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ K)) s) +
        (∑ s : Unit, 1 * log (1 / (softmax (θ K)).prob s true)) / (1 / 2 * (η₀ * 2 ^ K)) ≤
      (1 / 2) ^ K * (∑ s : Unit, 1 * (optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 s -
          stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1 (softmax (θ 0)) s) +
        (∑ s : Unit, 1 * log (1 / (softmax (θ 0)).prob s true)) / (1 / 2 * (η₀ * 2 ^ 0))) :=
  policyMirrorDescent_weighted_le M₁_stochastic γ0 γ1 (η := fun j => η₀ * 2 ^ j)
    (by simpa using hη₀) (fun k => by rw [pow_succ]; linarith [le_refl (η₀ * 2 ^ k)])
    hθ (σ := fun _ => true) (fun s => by rw [optimalValue_M₁]; norm_num [qValue, M₁])
    (d := fun _ => 1) (fun _ => zero_le_one) (fun y => by simp [M₁]) K

end CSLibExtTest.Algorithms.Lean.MDP.PolicyMirrorDescentLinear
