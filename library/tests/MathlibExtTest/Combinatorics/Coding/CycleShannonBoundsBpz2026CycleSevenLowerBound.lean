/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleSevenLowerBound

/-!
# Tests for the Buys–Polak–Zuiddam lower bound for the capacity of the seven-cycle

The code coordinate of the forty-block profile exceeds $367^{40}$, so the dimension-200 rate
of `bpz2026CycleSevenLowerBound` is strictly larger than the Polak–Schrijver rate
$367^{1/5}$. Combined with the theorem, the Polak–Schrijver rate is strictly below the
Shannon capacity of the seven-cycle. The code of `bpz2026CycleSevenConstruction` therefore has
more than $367^{40}$ words, and two distinct words of it differ by at least two modulo 7 in some
coordinate.
-/

namespace MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleSevenLowerBound

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

/-- The truncated code coordinate of the forty-block profile exceeds $367^{40}$. -/
theorem pow_lt_code : 367 ^ 40 < bpzC7Pi40.code.toNat := by
  decide +kernel

/-- The dimension-200 rate strictly exceeds the Polak–Schrijver rate $367^{1/5}$. -/
theorem polakSchrijver_rate_lt :
    ENNReal.rpow 367 ((5 : ℝ)⁻¹) <
      ENNReal.rpow (bpzC7Pi40.code.toNat : ENNReal) ((200 : ℝ)⁻¹) := by
  have h : (367 : ENNReal) ^ ((5 : ℝ)⁻¹) = ((367 ^ 40 : ℕ) : ENNReal) ^ ((200 : ℝ)⁻¹) := by
    rw [Nat.cast_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  change (367 : ENNReal) ^ ((5 : ℝ)⁻¹) < (bpzC7Pi40.code.toNat : ENNReal) ^ ((200 : ℝ)⁻¹)
  rw [h]
  exact ENNReal.rpow_lt_rpow (by exact_mod_cast pow_lt_code) (by norm_num)

/-- The Polak–Schrijver rate $367^{1/5}$ is strictly below the Shannon capacity of the
seven-cycle. -/
theorem polakSchrijver_rate_lt_capacity :
    ENNReal.rpow 367 ((5 : ℝ)⁻¹) < shannonCapacityCycle 7 :=
  polakSchrijver_rate_lt.trans_le bpz2026CycleSevenLowerBound

/-- The code has more than $367^{40}$ words: the forty-block construction beats the product of
forty copies of the 367-word code in length five. -/
example : ∃ A : Finset (Fin 200 → ZMod 7), IsCycleCode 7 A ∧ 367 ^ 40 < A.card := by
  obtain ⟨A, hA, hcard⟩ := bpz2026CycleSevenConstruction
  exact ⟨A, hA, hcard ▸ pow_lt_code⟩

/-- Two distinct words of the code differ by neither $-1$, $0$ nor $1$ in some coordinate. -/
example : ∃ A : Finset (Fin 200 → ZMod 7), A.card = bpzC7Pi40.code.toNat ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ i, a i - b i ≠ -1 ∧ a i - b i ≠ 0 ∧ a i - b i ≠ 1 := by
  obtain ⟨A, hA, hcard⟩ := bpz2026CycleSevenConstruction
  refine ⟨A, hcard, fun a ha b hb hab => ?_⟩
  by_contra h
  refine hab (isCycleCode_iff_eq_of_confusable.mp hA a ha b hb fun i => ?_)
  by_cases h₁ : a i - b i = -1
  · exact Or.inl h₁
  by_cases h₀ : a i - b i = 0
  · exact Or.inr (Or.inl h₀)
  exact Or.inr (Or.inr (Classical.byContradiction fun h₂ => h ⟨i, h₁, h₀, h₂⟩))

end MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleSevenLowerBound
