/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyTwoConsecutiveRunsOdd

/-!
# Tests for arithmetic progressions of negative-base happy numbers

We derive progressions containing several distinct integers in bases `-3`, `-5`, and `-7`,
including a progression with common difference `4` extracted from one with common difference `2`.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MathlibExtTest.NumberTheory.Digits
namespace NegativeBaseHappyNumbersIsNegBaseHappyTwoConsecutiveRunsOdd

open MetaMathlibExt

example : ∃ n : ℤ, IsNegBaseHappy (-3) n ∧ IsNegBaseHappy (-3) (n + 2) ∧
    IsNegBaseHappy (-3) (n + 4) := by
  obtain ⟨n, h⟩ := isNegBaseHappy_two_consecutive_runs_odd (-3) (by decide) (by decide) 3
  refine ⟨n, ?_, ?_, ?_⟩
  · simpa using h 0 (by decide)
  · simpa using h 1 (by decide)
  · simpa using h 2 (by decide)

example : ∃ n : ℤ, IsNegBaseHappy (-5) n ∧ IsNegBaseHappy (-5) (n + 2) ∧
    IsNegBaseHappy (-5) (n + 4) ∧ IsNegBaseHappy (-5) (n + 6) := by
  obtain ⟨n, h⟩ := isNegBaseHappy_two_consecutive_runs_odd (-5) (by decide) (by decide) 4
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · simpa using h 0 (by decide)
  · simpa using h 1 (by decide)
  · simpa using h 2 (by decide)
  · simpa using h 3 (by decide)

example : ∃ n : ℤ, ∀ (i : ℕ), i < 6 → IsNegBaseHappy (-7) (n + 4 * i) := by
  obtain ⟨n, h⟩ := isNegBaseHappy_two_consecutive_runs_odd (-7) (by decide) (by decide) 11
  refine ⟨n, ?_⟩
  intro i hi
  have hh := h (2 * i) (by omega)
  simpa [← mul_assoc] using hh

end NegativeBaseHappyNumbersIsNegBaseHappyTwoConsecutiveRunsOdd
end MathlibExtTest.NumberTheory.Digits
