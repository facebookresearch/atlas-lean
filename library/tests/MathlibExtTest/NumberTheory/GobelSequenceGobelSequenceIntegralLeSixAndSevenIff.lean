/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelSequenceGobelSequenceIntegralLeSixAndSevenIff
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.NumberTheory.GobelSequenceGobelSequenceIntegralLeSixAndSevenIff

open MetaMathlibExt

-- Göbel's original sequence takes the value 154 at index 6.
theorem gobel_two_two_six_eq : ∃ z : ℤ, gobelSequence 2 2 6 = z ∧ z = 154 := by
  obtain ⟨z, hz⟩ := gobelSequence_integral_le_six_and_seven_iff.1 2 2
    (by decide) (by decide) 6 (by decide) (by decide)
  have hval : gobelSequence 2 2 6 = ((154 : ℕ) : ℚ) := by norm_num [gobelSequence]
  refine ⟨z, hz, ?_⟩
  have hcast : (z : ℚ) = ((154 : ℕ) : ℚ) := by rw [← hz, hval]
  exact_mod_cast hcast

-- Integrality at index 6 with both parameters above 2.
theorem gobel_three_four_six_integral : ∃ z : ℤ, gobelSequence 3 4 6 = z :=
  gobelSequence_integral_le_six_and_seven_iff.1 3 4 (by decide) (by decide) 6
    (by decide) (by decide)

-- Integrality at index 5 with both parameters above 2.
theorem gobel_five_seven_five_integral : ∃ z : ℤ, gobelSequence 5 7 5 = z :=
  gobelSequence_integral_le_six_and_seven_iff.1 5 7 (by decide) (by decide) 5
    (by decide) (by decide)

-- At (2, 3) both congruences hold, so `g_{2,3}(7)` is not an integer.
theorem gobel_two_three_seven_nonintegral : ¬ ∃ z : ℤ, gobelSequence 2 3 7 = z := by
  have hiff := gobelSequence_integral_le_six_and_seven_iff.2 2 3 (by decide) (by decide)
  exact hiff.mpr ⟨by decide, by decide⟩

-- Periodicity: (8, 10) reduces to (2, 3), so `g_{8,10}(7)` is not an integer.
theorem gobel_eight_ten_seven_nonintegral : ¬ ∃ z : ℤ, gobelSequence 8 10 7 = z := by
  have hiff := gobelSequence_integral_le_six_and_seven_iff.2 8 10 (by decide) (by decide)
  exact hiff.mpr ⟨by decide, by decide⟩

-- At (2, 2) the `l`-congruence fails, so `g_{2,2}(7)` is the integer 3520.
theorem gobel_two_two_seven_eq : ∃ z : ℤ, gobelSequence 2 2 7 = z ∧ z = 3520 := by
  have hiff := gobelSequence_integral_le_six_and_seven_iff.2 2 2 (by decide) (by decide)
  have hRHS : ¬ (2 % 6 = 2 ∧ 2 % 7 = 3) := by decide
  have hex : ∃ z : ℤ, gobelSequence 2 2 7 = z := by
    by_contra hcon
    exact hRHS (hiff.mp hcon)
  obtain ⟨z, hz⟩ := hex
  have hval : gobelSequence 2 2 7 = ((3520 : ℕ) : ℚ) := by norm_num [gobelSequence]
  refine ⟨z, hz, ?_⟩
  have hcast : (z : ℚ) = ((3520 : ℕ) : ℚ) := by rw [← hz, hval]
  exact_mod_cast hcast

-- At (3, 3) the `k`-congruence fails, so `g_{3,3}(7)` is an integer.
theorem gobel_three_three_seven_integral : ∃ z : ℤ, gobelSequence 3 3 7 = z := by
  have hiff := gobelSequence_integral_le_six_and_seven_iff.2 3 3 (by decide) (by decide)
  have hRHS : ¬ (3 % 6 = 2 ∧ 3 % 7 = 3) := by decide
  by_contra hcon
  exact hRHS (hiff.mp hcon)

-- Corollary: the numerator of `g_{2,3}(7)` is not divisible by 7.
theorem seven_not_dvd_gobel_two_three_num : ¬ (7 : ℕ) ∣ 247456 * 247462 := by
  have hval : gobelSequence 2 3 7 = ((247456 * 247462 : ℕ) : ℚ) / 7 := by
    norm_num [gobelSequence]
  intro hdvd
  obtain ⟨q, hq⟩ := hdvd
  apply gobel_two_three_seven_nonintegral
  refine ⟨(q : ℤ), ?_⟩
  rw [hval, hq]
  push_cast
  norm_num

end MathlibExtTest.NumberTheory.GobelSequenceGobelSequenceIntegralLeSixAndSevenIff
