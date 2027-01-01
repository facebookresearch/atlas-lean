/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularInverseProductMeanOddCharacterTwistedWeightedSumFourthMoment

/-!
# Tests for the twisted fourth moment of weighted odd character sums

Specializations of `MetaMathlibExt.odd_character_twisted_weighted_sum_fourth_moment` at the
twist `ℓ = 0`, the exponent `6 + 1/2` and the odd moduli 3, 9 and 15.
-/

namespace MathlibExtTest.NumberTheory.ModularInverseProductMeanOddCharacterTwistedWeightedSumFourthMoment

open Finset

open Classical in
/-- Without twist and with exponent `6 + 1/2`, one constant controls the error at an odd prime,
an odd prime square and an odd modulus with two distinct prime factors. -/
example : ∃ C : ℝ, ∀ q ∈ ({3, 9, 15} : Finset ℕ),
    ‖∑ χ : DirichletCharacter ℂ q with χ.Odd,
        starRingEnd ℂ (χ (2 ^ 0)) * (‖∑ a ∈ Icc 1 q, (a : ℂ) * χ a‖ ^ 4 : ℝ) -
      (MetaMathlibExt.xuZhangConstant q * (3 * ((0 : ℕ) : ℝ) + 5) * (q : ℝ) ^ 3 *
        (q.totient : ℝ) ^ 4 / (72 * 2 ^ (0 + 1)) : ℝ)‖ ≤ C * (q : ℝ) ^ (6 + (1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ :=
    MetaMathlibExt.odd_character_twisted_weighted_sum_fourth_moment 0 (ε := 1 / 2) (by norm_num)
  refine ⟨C, fun q hq => ?_⟩
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact hC 3 le_rfl ⟨1, rfl⟩
  · exact hC 9 (by norm_num) ⟨4, rfl⟩
  · exact hC 15 (by norm_num) ⟨7, rfl⟩

end MathlibExtTest.NumberTheory.ModularInverseProductMeanOddCharacterTwistedWeightedSumFourthMoment
