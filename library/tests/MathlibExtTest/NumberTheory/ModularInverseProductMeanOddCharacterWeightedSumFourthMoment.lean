/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularInverseProductMeanOddCharacterWeightedSumFourthMoment

/-!
# Tests for the fourth moment of weighted odd character sums

Specializations of `MetaMathlibExt.odd_character_weighted_sum_fourth_moment` at the odd
moduli 5, 9 and 15.
-/

namespace MathlibExtTest.NumberTheory.ModularInverseProductMeanOddCharacterWeightedSumFourthMoment

open Finset

open Classical in
/-- One constant controls the fourth moment at an odd prime, an odd prime square, and an odd
modulus with two distinct prime factors. -/
example : ∃ C : ℝ,
    (∑ χ : DirichletCharacter ℂ 5 with χ.Odd, ‖∑ a ∈ Icc (1 : ℕ) 5, (a : ℂ) * χ a‖ ^ 4) ≤
      C * ((5 : ℕ) : ℝ) ^ 3 * ((Nat.totient 5 : ℕ) : ℝ) ^ 4 *
        Real.log (Real.log ((5 : ℕ) : ℝ)) ^ 2 ∧
    (∑ χ : DirichletCharacter ℂ 9 with χ.Odd, ‖∑ a ∈ Icc (1 : ℕ) 9, (a : ℂ) * χ a‖ ^ 4) ≤
      C * ((9 : ℕ) : ℝ) ^ 3 * ((Nat.totient 9 : ℕ) : ℝ) ^ 4 *
        Real.log (Real.log ((9 : ℕ) : ℝ)) ^ 2 ∧
    (∑ χ : DirichletCharacter ℂ 15 with χ.Odd, ‖∑ a ∈ Icc (1 : ℕ) 15, (a : ℂ) * χ a‖ ^ 4) ≤
      C * ((15 : ℕ) : ℝ) ^ 3 * ((Nat.totient 15 : ℕ) : ℝ) ^ 4 *
        Real.log (Real.log ((15 : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨C, hC⟩ := MetaMathlibExt.odd_character_weighted_sum_fourth_moment
  exact ⟨C, hC 5 (by norm_num) ⟨2, rfl⟩, hC 9 (by norm_num) ⟨4, rfl⟩,
    hC 15 (by norm_num) ⟨7, rfl⟩⟩

end MathlibExtTest.NumberTheory.ModularInverseProductMeanOddCharacterWeightedSumFourthMoment
