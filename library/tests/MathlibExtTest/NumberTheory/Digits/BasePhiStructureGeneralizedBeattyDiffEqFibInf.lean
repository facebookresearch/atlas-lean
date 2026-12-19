/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureGeneralizedBeattyDiffEqFibInf

/-!
# Tests for `generalizedBeatty_diff_eq_fibInf`

The infinite Fibonacci word starts `0100…`, so the lower Wythoff sequence `V(1, 0, 0)` has
first differences `2, 1, 2, 2` from `n = 1` on: `⌊2φ⌋ - ⌊φ⌋ = 2` and `⌊3φ⌋ - ⌊2φ⌋ = 1`. The
sequence `n ↦ 3n` has constant first differences `3`, so it is `V(0, 3, r')` for some `r'`. The
restriction to `n ≥ 1` is needed: `V(1, 0, 0)(1) - V(1, 0, 0)(0) = ⌊φ⌋ = 1`, while the formula
at `n = 0` reads the letter `x_0 = 0` and gives `2`.
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureGeneralizedBeattyDiffEqFibInf

open MetaMathlibExt

-- The letters `x_0 = 0` and `x_1 = 1` of the infinite Fibonacci word.
example : fibInf 0 = false ∧ fibInf 1 = true := by decide

-- `⌊2φ⌋ - ⌊φ⌋ = 2`, since `x_0 = 0`.
example : generalizedBeatty 1 0 0 2 - generalizedBeatty 1 0 0 1 = 2 := by
  have h := (generalizedBeatty_diff_eq_fibInf 1 0 0).1 1 le_rfl
  have hx : fibInf 0 = false := by decide
  simpa [hx] using h

-- `⌊3φ⌋ - ⌊2φ⌋ = 1`, since `x_1 = 1`.
example : generalizedBeatty 1 0 0 3 - generalizedBeatty 1 0 0 2 = 1 := by
  have h := (generalizedBeatty_diff_eq_fibInf 1 0 0).1 2 (by norm_num)
  have hx : fibInf 1 = true := by decide
  simpa [hx] using h

-- The sequence `n ↦ 3n` has first differences `3` whatever the letter, so it agrees from `n = 1`
-- on with a generalized Beatty sequence `V(0, 3, r')`.
example : ∃ r' : ℤ, ∀ n : ℕ, 1 ≤ n → (3 * n : ℤ) = generalizedBeatty 0 3 r' n := by
  obtain ⟨r', hr'⟩ := (generalizedBeatty_diff_eq_fibInf 0 0 0).2 3 3 (fun n : ℕ => (3 * n : ℤ))
    (fun n _ => by push_cast; split_ifs <;> ring)
  exact ⟨r', fun n hn => by simpa using hr' n hn⟩

-- At `n = 0` the first part fails: the difference is `⌊φ⌋ = 1`, the formula gives `2`.
example : generalizedBeatty 1 0 0 1 - generalizedBeatty 1 0 0 0 ≠
    if fibInf (0 - 1) then 1 + 0 else 2 * 1 + 0 := by
  have hφ : ⌊φ⌋ = 1 := by
    rw [Int.floor_eq_iff]
    exact ⟨by push_cast; exact Real.one_lt_goldenRatio.le,
      by push_cast; linarith [Real.goldenRatio_lt_two]⟩
  have hx : fibInf 0 = false := by decide
  simp [generalizedBeatty, hφ, hx]

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureGeneralizedBeattyDiffEqFibInf
