/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ExponentialWeightsPolicyIteration

/-!
# Tests for policy iteration with exponential weights

One state, two actions with rewards `1` (`true`) and `0` (`false`), `γ = 1/2`. The two action
values of every policy differ by `1`, the value of a policy is twice its probability of `true`,
and `V* = 2`.

* A constant error `ε` on the action `false`: the estimates are the action values of the current
  policy, plus `ε` at `false`. After `k` rounds the logits differ by `η k (1 - ε)`, and the loss is
  exactly `2 / (1 + exp (η k (1 - ε)))`.
* For `0 ≤ ε ≤ 1` these estimates lie in `[0, 2]`, and the theorem gives the average loss bound
  `2 (log 2 / (η K) + η / 2 + 2 ε)`.
-/

open Finset Real Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  StochasticPolicy

namespace CSLibExtTest.Algorithms.Lean.MDP.ExponentialWeightsPolicyIteration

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

/-- The action values of a policy `p` are `1 + p(true)` and `p(true)`. -/
theorem stochQValue_M₁ (p : StochasticPolicy Unit Bool) (b : Bool) :
    stochQValue M₁_stochastic γ0 γ1 p () b = (if b then 1 else 0) + p.prob () true := by
  have hV := congrFun (stochValue_M₁ p) ()
  simp only [stochQValue, qValue, Fintype.univ_unit, sum_singleton]
  rw [hV]
  simp only [M₁, one_mul]
  ring

/-- With a constant error `ε` on `false`, the logits differ by `η k (1 - ε)` after `k` rounds. -/
theorem logits_sub {η ε : ℝ} {Q : ℕ → Unit → Bool → ℝ}
    (hQ : ∀ k s b, Q k s b = stochQValue M₁_stochastic γ0 γ1
      (softmax fun s a => η * ∑ j ∈ range k, Q j s a) s b + if b then 0 else ε) (k : ℕ) :
    η * ∑ j ∈ range k, Q j () true - η * ∑ j ∈ range k, Q j () false = η * k * (1 - ε) := by
  rw [← mul_sub, ← sum_sub_distrib]
  have h : ∀ j, Q j () true - Q j () false = 1 - ε := fun j => by
    rw [hQ j () true, hQ j () false, stochQValue_M₁, stochQValue_M₁]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
    ring
  simp only [h, sum_const, card_range, nsmul_eq_mul]
  ring

/-- With a constant error `ε` on `false`, the loss after `k` rounds is
`2 / (1 + exp (η k (1 - ε)))`. -/
theorem loss_eq {η ε : ℝ} {Q : ℕ → Unit → Bool → ℝ}
    (hQ : ∀ k s b, Q k s b = stochQValue M₁_stochastic γ0 γ1
      (softmax fun s a => η * ∑ j ∈ range k, Q j s a) s b + if b then 0 else ε) (k : ℕ) :
    optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 () - stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1
        (softmax fun s a => η * ∑ j ∈ range k, Q j s a) () =
      2 / (1 + exp (η * k * (1 - ε))) := by
  have hd := logits_sub hQ k
  rw [optimalValue_M₁, stochValue_M₁, softmax_prob, Fintype.sum_bool,
    show η * ∑ j ∈ range k, Q j () true =
      η * ∑ j ∈ range k, Q j () false + η * k * (1 - ε) by linarith, exp_add]
  have h1 := exp_pos (η * ∑ j ∈ range k, Q j () false)
  have h2 := exp_pos (η * k * (1 - ε))
  field_simp
  ring

/-- For `0 ≤ ε ≤ 1` the theorem applies with the interval `[0, 2]`: the average loss over the
first `K` rounds is at most `2 (log 2 / (η K) + η / 2 + 2 ε)`. -/
example {η ε : ℝ} (hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {Q : ℕ → Unit → Bool → ℝ}
    (hQ : ∀ k s b, Q k s b = stochQValue M₁_stochastic γ0 γ1
      (softmax fun s a => η * ∑ j ∈ range k, Q j s a) s b + if b then 0 else ε)
    {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ range K, (optimalValue M₁ (1 / 2) M₁_stochastic γ0 γ1 () -
        stochValue M₁ (1 / 2) M₁_stochastic γ0 γ1
          (softmax fun s a => η * ∑ j ∈ range k, Q j s a) ())) / K ≤
      2 * (log 2 / (η * K) + η / 2 + 2 * ε) := by
  have hrange : ∀ k s b, (fun _ => (0 : ℝ)) s ≤ Q k s b ∧ Q k s b ≤ (fun _ => (0 : ℝ)) s + 2 := by
    intro k s b
    have hp0 := prob_nonneg (softmax fun s a => η * ∑ j ∈ range k, Q j s a) () true
    have hp1 := softmax_prob_le_one (fun s a => η * ∑ j ∈ range k, Q j s a) () true
    rw [hQ, stochQValue_M₁]
    cases b <;> simp <;> constructor <;> linarith
  have herr : ∀ k s b, |Q k s b - stochQValue M₁_stochastic γ0 γ1
      (softmax fun s a => η * ∑ j ∈ range k, Q j s a) s b| ≤ ε := by
    intro k s b
    rw [hQ]
    cases b <;> simp [abs_of_nonneg hε0, hε0]
  have h := (exponentialWeightsPolicyIteration_le M₁_stochastic γ0 γ1 hη (B := 2) (by norm_num)
    hrange herr hK ()).1
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  ring

end CSLibExtTest.Algorithms.Lean.MDP.ExponentialWeightsPolicyIteration
