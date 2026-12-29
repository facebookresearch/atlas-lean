/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Probability.Queueing.MMsBalance

/-! # Tests for the M/M/s balance distribution -/

open ProbabilityTheory

-- With no arrivals, all mass is at zero, including when the service capacity is greater than one.
example : ∃ π, IsMMsBalanceDistribution 2 0 3 π ∧ π 0 = 1 ∧ ∀ n, π (n + 1) = 0 := by
  have h := mms_balance_distribution 2 (by decide) (arrival := 0) (service := 3)
    (by norm_num) (by norm_num)
  obtain ⟨π, hπ⟩ := h.1.mpr (by norm_num)
  obtain ⟨_, hprefix, htail, hZ⟩ := h.2 π hπ
  have hZ' : 1 / π 0 = 1 := by
    simpa [Finset.sum_range_succ, Nat.factorial_succ] using hZ
  refine ⟨π, hπ, ?_, fun n ↦ ?_⟩
  · simpa [one_div] using congrArg (fun x : ℝ ↦ 1 / x) hZ'
  · by_cases hn : n + 1 ≤ 2
    · simpa [zero_pow (Nat.succ_ne_zero n)] using hprefix (n + 1) hn
    · simpa [zero_pow (Nat.succ_ne_zero n)] using htail (n + 1) (by omega)

-- Two servers at half load: enumerate both the prefix and the first step into the tail.
example : ∃! π, IsMMsBalanceDistribution 2 1 1 π ∧
    π 0 = 1 / 3 ∧ π 1 = 1 / 3 ∧ π 2 = 1 / 6 ∧ π 3 = 1 / 12 := by
  have h := mms_balance_distribution 2 (by decide) (arrival := 1) (service := 1)
    (by norm_num) (by norm_num)
  obtain ⟨π, hπ⟩ := h.1.mpr (by norm_num)
  obtain ⟨hunique, hprefix, htail, hZ⟩ := h.2 π hπ
  have hZ' : 1 / π 0 = 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hZ
    simpa only [one_div] using hZ
  have h0 : π 0 = 1 / 3 := by
    simpa [one_div] using congrArg (fun x : ℝ ↦ 1 / x) hZ'
  refine ⟨π, ⟨hπ, h0, ?_, ?_, ?_⟩, fun q hq ↦ hunique q hq.1⟩
  · simpa [h0, Nat.factorial_succ] using hprefix 1 (by decide)
  · norm_num [h0, Nat.factorial_succ] at ⊢
    have h2 := hprefix 2 (by decide)
    norm_num [h0, Nat.factorial_succ] at h2
    exact h2
  · have h3 := htail 3 (by decide)
    norm_num [h0, Nat.factorial_succ] at h3
    exact h3

-- At capacity the geometric ratio is one, so there is no probability solution.
example : ¬ ∃ π, IsMMsBalanceDistribution 2 6 3 π := by
  have h := mms_balance_distribution 2 (by decide) (arrival := 6) (service := 3)
    (by norm_num) (by norm_num)
  rw [h.1]
  norm_num

-- One server with no arrivals: a balance distribution exists, and it is the point mass at zero.
example : ∃ π : ℕ → ℝ, ((∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧ ∀ n, 0 * π n = 2 * π (n + 1)) ∧
    π 0 = 1 ∧ ∀ n, π (n + 1) = 0 := by
  have h := mm1_balance_distribution (arrival := 0) (service := 2) le_rfl (by norm_num)
  obtain ⟨π, hπ⟩ := h.1.mpr (by norm_num)
  refine ⟨π, hπ, ?_, fun n ↦ ?_⟩
  · simpa using h.2 π hπ 0
  · simpa using h.2 π hπ (n + 1)

-- One server at half load: the masses are `(1 / 2) ^ (n + 1)`.
example (π : ℕ → ℝ) (hπ : (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧ ∀ n, 1 * π n = 2 * π (n + 1))
    (n : ℕ) : π n = (1 / 2) ^ (n + 1) := by
  rw [(mm1_balance_distribution (arrival := 1) (service := 2) (by norm_num)
    (by norm_num)).2 π hπ n]
  ring

-- One server at capacity, `λ = μ`: no balance distribution exists.
example : ¬ ∃ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧ ∀ n, 3 * π n = 3 * π (n + 1) := by
  rw [(mm1_balance_distribution (arrival := 3) (service := 3) (by norm_num) (by norm_num)).1]
  exact lt_irrefl 3
