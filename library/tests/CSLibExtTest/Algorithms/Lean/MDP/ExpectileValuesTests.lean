/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ExpectileValues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the values learned by implicit Q-learning

* Two actions of values $1$ and $0$, the first one taken by the data with probability $1/100$:
  the $9/10$-expectile of the action value is $1/12$, and the $99/100$-expectile is $1/2$.
* Two actions of values $1$ and $0$, the first one taken by the data with probability $1/10$: the
  $9/10$-expectile of the action value is $1/2$.
* The chain of $10$ decisions toward a goal, data that take the good action with probability
  $1/10$, the level $\tau = 9/10$ and the discount $\gamma = 1/2$: both operators have a fixed
  point, the expectile value at the start is $(1/4)^{10}$, the in-data optimum at the start is
  $(1/2)^{10}$, and their ratio is $1/1024$.

Every hypothesis of the examples is proved.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.MachineLearning.Expectile

-- Data that take the action `true` with probability `p`.
private noncomputable def coin (p : ℝ) : Bool → ℝ := fun a => if a then p else 1 - p

-- The value `1` for the action `true` and `0` for the action `false`.
private noncomputable def oneZero : Bool → ℝ := fun a => if a then 1 else 0

-- The expectile of two action values `1` and `0`, by the closed form for two values.
private lemma expectile_coin {p τ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 < τ) (h1 : τ < 1) :
    dataExpectile (coin p) oneZero τ = τ * p / (τ * p + (1 - τ) * (1 - p)) := by
  have h := (dataExpectile_gap (μ := coin p) (q := oneZero) (m := 0) (M := 1)
    (fun a => by cases a <;> simp [coin] <;> linarith) (by simp [coin]) h0 h1
    (fun a _ => by cases a <;> simp [oneZero])).2.2 (fun a _ => by cases a <;> simp [oneZero])
  rw [h.1]
  simp [oneZero, coin]

example : dataExpectile (coin (1 / 100)) oneZero (9 / 10) = 1 / 12 := by
  rw [expectile_coin (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : dataExpectile (coin (1 / 100)) oneZero (99 / 100) = 1 / 2 := by
  rw [expectile_coin (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : dataExpectile (coin (1 / 10)) oneZero (9 / 10) = 1 / 2 := by
  rw [expectile_coin (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- The chain of decisions toward a goal is a stochastic process.
private lemma goalChain_stochastic (H : ℕ) : (goalChain H).Stochastic := by
  refine ⟨fun k a k' => by simp only [goalChain]; split_ifs <;> norm_num, fun k a => ?_⟩
  obtain ⟨t, ht, htk⟩ : ∃ t, t < H + 2 ∧
      (if (k : ℕ) < H ∧ a = true then (k : ℕ) + 1 else H + 1) = t :=
    ⟨_, by split_ifs <;> omega, rfl⟩
  simp only [goalChain, htk]
  rw [Finset.sum_boole, Finset.card_eq_one.2 ⟨⟨t, ht⟩, by ext k'; simp [Fin.ext_iff]⟩]
  simp

example : ∃ Q Qs : Fin (10 + 2) → Bool → ℝ,
    expectileBellman (goalChain 10) (1 / 2) (fun _ a => if a then 1 / 10 else 1 - 1 / 10) (9 / 10) Q =
      Q ∧
    supportBellman (goalChain 10) (1 / 2) (fun _ a => if a then 1 / 10 else 1 - 1 / 10) Qs = Qs ∧
    dataExpectile (fun a => if a then 1 / 10 else 1 - 1 / 10) (Q 0) (9 / 10) = (1 / 4) ^ 10 ∧
    supportMax (fun a => if a then 1 / 10 else 1 - 1 / 10) (Qs 0) = (1 / 2) ^ 10 ∧
    ((1 / 4 : ℝ) ^ 10) / (1 / 2) ^ 10 = 1 / 1024 := by
  have hμ0 : ∀ (_ : Fin (10 + 2)) (a : Bool), 0 ≤ (if a then 1 / 10 else 1 - 1 / 10 : ℝ) := by
    intro _ a; cases a <;> norm_num
  have hμ1 : ∀ _ : Fin (10 + 2), ∑ a : Bool, (if a then 1 / 10 else 1 - 1 / 10 : ℝ) = 1 := by
    intro _; simp
  have hspec := expectileBellman_spec (goalChain_stochastic 10) (γ := 1 / 2) (by norm_num)
    (by norm_num) hμ0 hμ1
  obtain ⟨Q, hQ, -⟩ := hspec.2.1 (9 / 10) (by norm_num) (by norm_num)
  obtain ⟨Qs, hQs, -⟩ := hspec.2.2.2.1
  obtain ⟨hv, hw⟩ := goalChain_values 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hQ hQs
  refine ⟨Q, Qs, hQ, hQs, ?_, ?_, by norm_num⟩
  · rw [hv]; norm_num
  · rw [hw]
