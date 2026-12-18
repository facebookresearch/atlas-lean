/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceLogUnitDetAsymptotic

/-!
# Tests for determinants of logarithms in a split Thue family

The tests specialize the two-sided bound to the smallest and largest allowed minors.
-/

open MetaMathlibExt

example {d : ℕ} {G : ℕ → ℕ → ℤ} {γ : ℕ → ℝ} {δ : ℕ → ℂ}
    (hF : IsSplitThueRecurrenceFamily d G γ δ) (hγ₁ : 0 < γ 1)
    (α : ℕ → ℕ → ℝ) (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N : ℕ, ∀ n ≥ N,
      c₁ * (n : ℝ) ≤ |Real.log (α n 1 - G 1 n)| ∧
        |Real.log (α n 1 - G 1 n)| ≤ c₂ * (n : ℝ) := by
  have hd : 3 ≤ d := hF.1
  simpa using splitThue_recurrence_logUnitDet_asymptotic hF hγ₁ α hα 1
    (by omega) (by omega)

example {d : ℕ} {G : ℕ → ℕ → ℤ} {γ : ℕ → ℝ} {δ : ℕ → ℂ}
    (hF : IsSplitThueRecurrenceFamily d G γ δ) (hγ₁ : 0 < γ 1)
    (α : ℕ → ℕ → ℝ) (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N : ℕ, ∀ n ≥ N,
      let B := Matrix.of fun a b : Fin (d - 1) =>
        Real.log (α n ((a : ℕ) + 1) - G ((b : ℕ) + 1) n)
      B.det ≠ 0 ∧ c₁ ≤ |B.det| / (n : ℝ) ^ (d - 1) ∧
        |B.det| / (n : ℝ) ^ (d - 1) ≤ c₂ := by
  have hd : 3 ≤ d := hF.1
  obtain ⟨c₁, hc₁, c₂, hc₂, N, hN⟩ :=
    splitThue_recurrence_logUnitDet_asymptotic hF hγ₁ α hα (d - 1) (by omega) le_rfl
  refine ⟨c₁, hc₁, c₂, hc₂, max N 1, ?_⟩
  intro n hn
  dsimp only
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : 0 < (n : ℝ) ^ (d - 1) := pow_pos hnpos _
  obtain ⟨hl, hu⟩ := hN n (by omega)
  exact ⟨abs_pos.mp (lt_of_lt_of_le (mul_pos hc₁ hpow) hl),
    (le_div_iff₀ hpow).mpr hl, (div_le_iff₀ hpow).mpr hu⟩
