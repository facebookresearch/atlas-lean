/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AveragedValueIterationSamples

/-!
# Tests for averaged value iteration

* With exact updates `Q_k(v) = r + γ P v`, item 2 of the error propagation gives `V* - u_K ≤ 2 (H +
  K) γ^K`.
* The total variance bound applies to the optimal value and a greedy policy for it.
* On the two-state chain that jumps uniformly, with rewards `1` and `-1` and `γ = 1/2`, the value
  of the only policy is `(1, -1)`, its standard deviation is `1` at both states, and the discounted
  sum of standard deviations is `g_k = 2 (1 - 2^{-k})`, below the bound `3 H^{3/2} = 6√2`.
* The hypotheses of the sample complexity theorem are satisfiable: for one state and one action,
  `γ = 1/2`, `ε = δ = 1/2`, the numbers `K = 780` and `m = 374360000` satisfy them.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.AveragedValueIteration

open Cslib.Algorithms.Lean.MarkovDecision Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- With exact updates, `V* - u_K ≤ 2 (H + K) γ^K`. -/
example {M : MDP S A ℝ} (hM : M.Stochastic) (hr : ∀ x a, |M.reward x a| ≤ 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (g : (S → A → ℝ) → S → A)
    (hg : ∀ (f : S → A → ℝ) (x : S) (b : A), f x b ≤ f x (g f x)) (K : ℕ) (x : S) :
    optimalValue M γ hM hγ0 hγ1 x - nonstationaryValue M γ hM hγ0 hγ1
        (fun k => g (avgIter γ (fun _ v => qValue M γ v) k).1) K x ≤
      2 * (1 / (1 - γ) + K) * γ ^ K := by
  have h := averagedValueIteration_error_propagation hM hr hγ0 hγ1 (fun _ v => qValue M γ v) hg
  dsimp only at h
  have := h.2.1 K 0 (fun k _ x a => by simp) x
  linarith

-- The two-state chain that jumps uniformly, with rewards `1` and `-1`.
private noncomputable def chain : MDP (Fin 2) Unit ℝ where
  reward x _ := if x = 0 then 1 else -1
  prob _ _ _ := 1 / 2

-- The chain is stochastic.
private theorem chain_stochastic : chain.Stochastic :=
  ⟨fun _ _ _ => by simp [chain], fun _ _ => by simp [chain]⟩

-- The value `(1, -1)` of the only policy, at `γ = 1/2`.
private noncomputable def chainValue : Fin 2 → ℝ := fun x => if x = 0 then 1 else -1

/-- On the two-state chain with `γ = 1/2`, the discounted sum of standard deviations is
`2 (1 - 2^{-k})`, below the bound `3 H^{3/2}` with `H = 2`. -/
example (k : ℕ) (x : Fin 2) :
    accumulatedStd chain (1 / 2) (fun _ _ => ()) (fun _ => chainValue) k x = 2 * (1 - (1 / 2) ^ k) ∧
      accumulatedStd chain (1 / 2) (fun _ _ => ()) (fun _ => chainValue) k x ≤
        3 * (1 / (1 - 1 / 2)) * √(1 / (1 - 1 / 2)) := by
  have hsum : ∀ f : Fin 2 → ℝ, ∑ y, f y = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hstd : ∀ y, stdDev chain chainValue y () = 1 := fun y => by
    simp only [stdDev, chain, chainValue, hsum]
    norm_num
  have hexact : ∀ k x, accumulatedStd chain (1 / 2) (fun _ _ => ()) (fun _ => chainValue) k x =
      2 * (1 - (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp [accumulatedStd]
    | succ k ih =>
      intro x
      simp only [accumulatedStd]
      rw [hstd, hsum, ih, ih]
      simp only [chain]
      ring
  refine ⟨hexact k x, ?_⟩
  refine accumulatedStd_le chain_stochastic (fun x a => ?_) (by norm_num) (by norm_num)
    (fun y => ?_) (fun k y => ?_) k x
  · fin_cases x <;> simp [chain]
  · fin_cases y <;> simp [chainValue] <;> norm_num
  · fin_cases y <;> simp [policyBellman, qValue, chain, chainValue, hsum]

-- The MDP with one state and one action.
private def single : MDP Unit Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

/-- The hypotheses of the sample complexity theorem are satisfiable: one state and one action,
`γ = 1/2`, `ε = δ = 1/2`, `K = 780` iterations and `m = 374360000` samples per iteration. -/
example : 1 - 1 / 2 ≤ ∑ y ∈ univ.filter (fun y : Fin 780 → Fin 374360000 → Unit → Unit → Unit =>
      ∀ x, optimalValue single (1 / 2) ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [single]⟩
          (by norm_num) (by norm_num) x -
        nonstationaryValue single (1 / 2) ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [single]⟩
          (by norm_num) (by norm_num)
          (fun k => (fun _ _ => ()) (avgIter (1 / 2) (fun k v x a => single.reward x a +
            1 / 2 / (374360000 : ℕ) *
              ∑ i, if h : k < 780 then v (y ⟨k, h⟩ i x a) else 0) k).1) 780 x ≤ 1 / 2),
      ∏ k, ∏ i, ∏ x, ∏ a, single.prob x a (y k i x a) := by
  have hlog : ∀ t : ℝ, 0 < t → Real.log t ≤ t - 1 := fun t ht => Real.log_le_sub_one_of_pos ht
  refine averagedValueIteration_sample_complexity single _ (fun _ _ => by simp [single])
    (by norm_num) (by norm_num) (fun _ _ => ()) (fun _ _ _ => le_rfl) (by norm_num) ?_
    (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · have := hlog (10 / ((1 - 1 / 2) * (1 / 2))) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := hlog (6 * (780 : ℕ) * Fintype.card Unit * Fintype.card Unit / (1 / 2)) (by norm_num)
    norm_num at this ⊢
    linarith

end CSLibExtTest.Algorithms.Lean.MDP.AveragedValueIteration
