/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarDecomposableSetNcardLe
import Mathlib.Tactic.Positivity

open MetaMathlibExt

-- One constant controls the density among all binary strings at every length.
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ d v : ℝ, 0 < d → 0 < v →
    ((lunarDecomposableSet 2 n).ncard : ℝ) / 2 ^ (n + 1) ≤ C *
      ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2))) +
        (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (d / 2 - (n + 1) / 3) +
        v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * (2 : ℝ) ^ (d / 2 - n / 2) +
        (n : ℝ) ^ 2 * (2 : ℝ) ^ (-v)) := by
  obtain ⟨C, hC, h⟩ := lunarDecomposableSet_ncard_le (b := 2) le_rfl
  refine ⟨C, hC, ?_⟩
  intro n hn d v hd hv
  rw [div_le_iff₀ (by positivity), mul_right_comm C]
  simpa only [Nat.cast_ofNat] using h n hn d v hd hv

-- In base ten, a bound below the total number of strings yields a witness outside the set.
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ d v : ℝ, 0 < d → 0 < v →
    C * ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2))) +
      (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (d / 2 - (n + 1) / 3) +
      v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * (10 : ℝ) ^ (d / 2 - n / 10) +
      (n : ℝ) ^ 2 * (2 : ℝ) ^ (-v)) < 1 → ∃ h, h ∉ lunarDecomposableSet 10 n := by
  obtain ⟨C, hC, h⟩ := lunarDecomposableSet_ncard_le (b := 10) (by decide)
  refine ⟨C, hC, ?_⟩
  intro n hn d v hd hv hlt
  by_contra! hall
  have he : lunarDecomposableSet 10 n = Set.univ := Set.eq_univ_of_forall hall
  have hc := h n hn d v hd hv
  rw [he, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm C] at hc
  exact (not_lt_of_ge hc) (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < 10 ^ (n + 1)))
