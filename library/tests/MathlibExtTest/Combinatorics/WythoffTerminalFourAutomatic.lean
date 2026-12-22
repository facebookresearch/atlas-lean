/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffTerminalFourAutomatic

/-!
# Tests for the golden-ratio formula of Wythoff's game with terminal positions up to total 4

The first two terms `a 0 = 5` and `a 1 = 6` of the mex sequence force `g₄ 1 = 2` and
`g₄ 2 = 2` for every sequence `g₄` the formula allows, as in the prefix `1221…` of `g₄` that the
source prints, and the bound `g₄ ≤ 2` puts each `a n` within `2` of `⌊(n + 2)φ⌋`.

## References

* [Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking
  Maneuvers* (Section 3.3, p. 14, and Theorem 14, p. 15)][renard2026wythoff]
-/

namespace MathlibExtTest.Combinatorics.WythoffTerminalFourAutomatic

open MetaMathlibExt

private theorem floor_two_mul_goldenRatio : ⌊(2 : ℝ) * Real.goldenRatio⌋ = 3 := by
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;>
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

private theorem floor_three_mul_goldenRatio : ⌊(3 : ℝ) * Real.goldenRatio⌋ = 4 := by
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;>
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

-- Every sequence the formula allows takes the value `2` at `1` and at `2`.
private theorem values_one_two (g : ℕ → ℕ)
    (hg : ∀ n, (wythoffMexA 4 n : ℤ) = ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ + g (n + 1) ∧
      (wythoffMexB 4 n : ℤ) = ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋ + g (n + 1) + 3) :
    g 1 = 2 ∧ g 2 = 2 := by
  have h0 := (hg 0).1
  have h1 := (hg 1).1
  rw [wythoffMexA_zero] at h0
  rw [wythoffMexA_one 4 (by norm_num)] at h1
  norm_num [floor_two_mul_goldenRatio, floor_three_mul_goldenRatio] at h0 h1
  omega

-- The theorem gives a Fibonacci-automatic sequence with `g₄ 1 = 2` and `g₄ 2 = 2`.
example : ∃ g₄ : ℕ → ℕ, IsFibonacciAutomatic g₄ ∧ g₄ 1 = 2 ∧ g₄ 2 = 2 := by
  obtain ⟨g₄, hauto, -, hg⟩ := exists_fibonacciAutomatic_wythoffTerminal_four
  exact ⟨g₄, hauto, values_one_two g₄ hg⟩

-- Each `a n` lies between `⌊(n + 2)φ⌋` and `⌊(n + 2)φ⌋ + 2`.
example (n : ℕ) : ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ ≤ wythoffMexA 4 n ∧
    (wythoffMexA 4 n : ℤ) ≤ ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ + 2 := by
  obtain ⟨g₄, -, hle, hg⟩ := exists_fibonacciAutomatic_wythoffTerminal_four
  have := hle (n + 1)
  rw [(hg n).1]
  omega

end MathlibExtTest.Combinatorics.WythoffTerminalFourAutomatic
