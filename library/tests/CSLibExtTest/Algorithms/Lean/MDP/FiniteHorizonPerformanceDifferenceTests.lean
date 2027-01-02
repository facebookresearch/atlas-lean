/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.FiniteHorizonPerformanceDifference
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for the finite-horizon performance difference lemma

* The guarantee of policy search by dynamic programming: if each decision rule `π_t` is
  `ε`-optimal under `μ_t` among the rules of a class containing every `ρ_t`, then with `γ = 1` and
  rewards in `[0, 1]` the loss is at most `∑_{t<H} (ε + (H - t) ‖d_t - μ_t‖₁)`.
* The bound is attained: `H = 1`, two states, `d₀` the point mass at state `0`, `μ₀` uniform and
  action-value differences `+1` and `-1`; then `ε₀ = 0` and the loss and the bound are both `1`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.FiniteHorizonPerformanceDifference

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-- With `γ = 1` the factor `∑_{k < H - t} γ^k` is `H - t`. -/
example (H t : ℕ) : ∑ k ∈ Finset.range (H - t), (1 : ℝ) ^ k = (H - t : ℕ) := by simp

/-- **Policy search by dynamic programming.** If, for every `t < H`, the rule `π_t` comes within
`ε` of every rule `π'` of a class `C` in the `μ_t`-average of the action values of
`(π_{t+1}, π_{t+2}, …)`, the rewards lie in `[0, 1]` and `γ = 1`, then every policy `ρ` with all
its rules in `C` gains at most `∑_{t<H} (ε + (H - t) ‖d_t - μ_t‖₁)` over `π`, where `d_t` is the
state distribution of `ρ` at stage `t`. -/
example {M : MDP S A ℝ} (hM : M.Stochastic) (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (H : ℕ) (π ρ : ℕ → S → A) (C : Set (S → A)) (hρ : ∀ t, ρ t ∈ C) (μ : ℕ → S → ℝ) (ε : ℝ)
    (hπ : ∀ t < H, ∀ π' ∈ C,
      ∑ s, μ t s * qValue M 1 (nStageValue M 1 (fun k => π (t + 1 + k)) (H - t - 1) 0) s (π' s) ≤
        ∑ s, μ t s * qValue M 1 (nStageValue M 1 (fun k => π (t + 1 + k)) (H - t - 1) 0) s
          (π t s) + ε)
    (d : ℕ → S → ℝ) (hd : ∀ t y, d (t + 1) y = ∑ s, d t s * M.prob s (ρ t s) y) :
    ∑ s, d 0 s * (nStageValue M 1 ρ H 0 s - nStageValue M 1 π H 0 s) ≤
      ∑ t ∈ Finset.range H, (ε + (H - t : ℕ) * ∑ s, |d t s - μ t s|) := by
  have h := (nStageValue_performance_difference (M := M) (γ := 1) π ρ H d hd).2 hM zero_le_one 1
    (fun s a s' a' => by linarith [(hr s a).2, (hr s' a').1]) μ (fun _ => ε) fun t ht => by
      have := hπ t ht (ρ t) (hρ t)
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
  simpa using h

/-- Two states, two actions; the reward is `1` when the action is `true` at state `0` or `false`
at state `1`, and `0` otherwise; every action keeps the state. -/
noncomputable def ex : MDP (Fin 2) Bool ℝ where
  reward s a := if (s = 0) = (a = true) then 1 else 0
  prob s _ s' := if s' = s then 1 else 0

theorem ex_stochastic : ex.Stochastic :=
  ⟨fun _ _ _ => by simp only [ex]; split_ifs <;> norm_num, fun s _ => by simp [ex]⟩

/-- **The bound is attained.** With `H = 1`, `γ = 1`, `ρ` always `true`, `π` always `false`,
`d₀ = (1, 0)` (kept by `ρ`), `μ₀ = (1/2, 1/2)` and `R = 1`: the action-value differences are
`+1` and `-1`, so `ε₀ = 0` satisfies the hypothesis, and the loss and the bound are both `1`. -/
example :
    let π : ℕ → Fin 2 → Bool := fun _ _ => false
    let ρ : ℕ → Fin 2 → Bool := fun _ _ => true
    let d : ℕ → Fin 2 → ℝ := fun _ => ![1, 0]
    let μ : ℕ → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
    (∀ t y, d (t + 1) y = ∑ s, d t s * ex.prob s (ρ t s) y) ∧
    (∀ s a s' a', ex.reward s a - ex.reward s' a' ≤ 1) ∧
    ∑ s, μ 0 s * (qValue ex 1 (nStageValue ex 1 (fun k => π (0 + 1 + k)) (1 - 0 - 1) 0) s
      (ρ 0 s) - qValue ex 1 (nStageValue ex 1 (fun k => π (0 + 1 + k)) (1 - 0 - 1) 0) s
      (π 0 s)) ≤ 0 ∧
    ∑ s, d 0 s * (nStageValue ex 1 ρ 1 0 s - nStageValue ex 1 π 1 0 s) = 1 ∧
    ∑ t ∈ Finset.range 1, (1 : ℝ) ^ t * (0 + 1 * (∑ k ∈ Finset.range (1 - t), (1 : ℝ) ^ k) *
      ∑ s, |d t s - μ t s|) = 1 := by
  intro π ρ d μ
  refine ⟨fun t y => ?_, fun s a s' a' => ?_, ?_, ?_, ?_⟩
  · fin_cases y <;> simp [d, ρ, ex]
  · simp only [ex]
    split_ifs <;> norm_num
  · simp [μ, ρ, π, nStageValue, qValue, ex, Fin.sum_univ_two]
  · simp [d, ρ, π, nStageValue, policyBellman, qValue, ex, Fin.sum_univ_two]
  · simp [d, μ, Fin.sum_univ_two]
    norm_num [abs_of_pos]

end CSLibExtTest.Algorithms.Lean.MDP.FiniteHorizonPerformanceDifference
