/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiDigitsDotOne
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `basePhi_digits_dot_one`

The digits `10 · 1` never occur, so `10.1` is not the base phi expansion of a natural number.
The expansion `1000.1001` of `5` has the digits `00 · 1`, so `5 = 3 ⌊φ⌋ + 1 + 1` lies in
`V(3, 1, 1)`. Conversely `12 = 3 ⌊2 φ⌋ + 2 + 1` lies in `V(3, 1, 1)`, so every base phi expansion
of `12` has the digits `00 · 1`. The expansion `10.01` of `2` has the digits `10 · 0`, so `2` is
not in `V(3, 1, 1)`.
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiDigitsDotOne

open MetaMathlibExt

-- The expansion `10.1` has the digits `10 · 1`, so it is not the base phi expansion of any
-- natural number `N ≥ 1`.
example (N : ℕ) (hN : 1 ≤ N) : basePhiValue {1, -1} ≠ N := by
  intro h
  have hS : IsBasePhiExpansion N {1, -1} := ⟨by unfold IsBergmanExpansion; decide, h⟩
  exact (basePhi_digits_dot_one N hN _ hS).1 (by simp [HasDigitBlock])

-- `1000.1001` is the base phi expansion of `5`: `φ ^ 3 + φ ^ (-1) + φ ^ (-4) = 5`.
private theorem isBasePhiExpansion_five : IsBasePhiExpansion 5 {3, -1, -4} := by
  refine ⟨by unfold IsBergmanExpansion; decide, ?_⟩
  have h1 : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have h4 : φ ^ (-4 : ℤ) = (φ - 1) ^ 4 := by
    rw [← h1, ← zpow_natCast, ← zpow_mul]
    norm_num
  have h3 : φ ^ (3 : ℤ) = φ ^ 3 := zpow_ofNat φ 3
  rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h3, h4]
  linear_combination (φ ^ 2 - 2 * φ + 5) * Real.goldenRatio_sq

-- The digits `00 · 1` of `1000.1001` put `5` in `V(3, 1, 1)`.
example : (5 : ℤ) ∈ beattySet 3 1 1 := by
  have h := (basePhi_digits_dot_one 5 (by norm_num) _ isBasePhiExpansion_five).2
  exact_mod_cast h.mp (by simp [HasDigitBlock])

-- `12 = 3 ⌊2 φ⌋ + 2 + 1` lies in `V(3, 1, 1)`, so every base phi expansion of `12` has the
-- digits `00 · 1`.
example (S : Finset ℤ) (hS : IsBasePhiExpansion 12 S) :
    (1 : ℤ) ∉ S ∧ (0 : ℤ) ∉ S ∧ (-1 : ℤ) ∈ S := by
  have hfloor : ⌊((2 : ℕ) : ℝ) * φ⌋ = 3 := by
    rw [Int.floor_eq_iff]
    have := Real.goldenRatio_lt_two
    have := Real.goldenRatio_sq
    have := Real.goldenRatio_pos
    push_cast
    constructor <;> nlinarith
  have hmem : ((12 : ℕ) : ℤ) ∈ beattySet 3 1 1 := ⟨2, by norm_num, by
    simp only [generalizedBeatty, hfloor]
    norm_num⟩
  simpa [HasDigitBlock] using (basePhi_digits_dot_one 12 (by norm_num) S hS).2.mpr hmem

-- The expansion `10.01` of `2` has the digits `10 · 0`, so `2` is not in `V(3, 1, 1)`.
example : (2 : ℤ) ∉ beattySet 3 1 1 := by
  have hS : IsBasePhiExpansion 2 {1, -2} :=
    ⟨isBergmanExpansion_one_neg_two, by rw [basePhiValue_one_neg_two]; norm_num⟩
  intro h
  have := (basePhi_digits_dot_one 2 (by norm_num) _ hS).2.mpr (by exact_mod_cast h)
  simp [HasDigitBlock] at this

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiDigitsDotOne
