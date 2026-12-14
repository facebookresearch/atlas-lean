/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.InterbankLendingGame

/-!
# Tests for the interbank lending game

The parameter conditions are satisfiable; under `q² ≤ ε` the running and terminal costs are
nonnegative, so the expected cost in `[0, ∞]` loses nothing; and when `N > 0` and every bank is at
or below the default level at one time in `[0, T]`, the systemic event occurs.
-/

open MathlibExt.Probability.FiniteProbability
open scoped NNReal

namespace Domains.Economics.Finance.InterbankLendingGame

/-- LendingGameParameters with `a = 0`, `σ = 1`, `ρ = 0`, `q = ε = c = 1`, `T = 1` and `D = -1`. -/
noncomputable example : LendingGameParameters :=
  ⟨0, 1, 0, 1, 1, 1, 1, -1, le_rfl, one_pos, by norm_num, zero_le_one, one_pos, one_pos, one_pos,
    by norm_num, by norm_num⟩

variable {N : ℕ}

example (p : LendingGameParameters) (i : Fin N) (x : Fin N → ℝ) (α : ℝ) :
    0 ≤ bankRunningCost p i x α := by
  have hq := p.q_sq_le
  have h : bankRunningCost p i x α = (α - p.q * (sampleMean x - x i)) ^ 2 / 2 +
      (p.ε - p.q ^ 2) / 2 * (sampleMean x - x i) ^ 2 := by
    simp only [bankRunningCost]
    ring
  rw [h]
  have : 0 ≤ p.ε - p.q ^ 2 := by linarith
  positivity

example (p : LendingGameParameters) (i : Fin N) (x : Fin N → ℝ) : 0 ≤ bankTerminalCost p i x := by
  have := p.c_pos
  simp only [bankTerminalCost]
  positivity

example [NeZero N] {Ω : Type*} (p : LendingGameParameters) (X : ℝ≥0 → Ω → Fin N → ℝ) (ω : Ω)
    (h : ∃ t ≤ p.T, ∀ i, X t ω i ≤ p.D) : ω ∈ systemicEvent p X := by
  obtain ⟨t, ht, hD⟩ := h
  refine ⟨t, ht, ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsum : ∑ j, X t ω j ≤ ∑ _j : Fin N, p.D := Finset.sum_le_sum fun j _ ↦ hD j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [sampleMean_eq_sum_div, Fintype.card_fin, div_le_iff₀ hN]
  linarith

end Domains.Economics.Finance.InterbankLendingGame
