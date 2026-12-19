/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructure
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the recursive structure theorem for base phi expansions, part (A)

At $n = 2$ ($L_1 = 1$, $L_2 = 3$, $L_3 = 4$, $L_5 = 11$) each part determines an expansion from a
smaller one: part (I) with $k = 2$ gives $\beta(13)$ from $\beta(6) = 1010 \cdot 0001$, part (K)
with $k = 1$ gives $\beta(16)$ from $\beta(5) = 1000 \cdot 1001$, and part (J) with $k = 1$ gives
$\beta(15)$ from $\beta(4) = 101 \cdot 01$. The last test shows that the digit facts of part (I)
fail at $k = 3$, just outside its range: $\beta(7) = 10000 \cdot 0001$.
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructure

open MetaMathlibExt

private theorem lucasNumber_values :
    lucasNumber 2 = 3 ∧ lucasNumber 3 = 4 ∧ lucasNumber 5 = 11 := by
  decide

private theorem inv_goldenRatio_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  ring

/-- `β(6) = 1010 · 0001`, with digits `1` at positions `3`, `1` and `-4`. -/
private theorem isBasePhiExpansion_six : IsBasePhiExpansion 6 {3, 1, -4} := by
  refine ⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩
  rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide), zpow_one,
    zpow_ofNat, zpow_neg, zpow_ofNat, ← inv_pow, inv_goldenRatio_eq]
  push_cast
  linear_combination (φ ^ 2 - 2 * φ + 5) * Real.goldenRatio_sq

/-- `β(5) = 1000 · 1001`, with digits `1` at positions `3`, `-1` and `-4`. -/
private theorem isBasePhiExpansion_five : IsBasePhiExpansion 5 {3, -1, -4} := by
  refine ⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩
  rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    zpow_ofNat, zpow_neg, zpow_one, zpow_neg, zpow_ofNat, ← inv_pow, inv_goldenRatio_eq]
  push_cast
  linear_combination (φ ^ 2 - 2 * φ + 5) * Real.goldenRatio_sq

/-- `β(4) = 101 · 01`, with digits `1` at positions `2`, `0` and `-2`. -/
private theorem isBasePhiExpansion_four : IsBasePhiExpansion 4 {2, 0, -2} := by
  refine ⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩
  rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    zpow_ofNat, zpow_zero, zpow_neg, zpow_ofNat, ← inv_pow, inv_goldenRatio_eq]
  push_cast
  linear_combination 2 * Real.goldenRatio_sq

/-- Part (I) at `n = 2`, `k = 2`: every base phi expansion of `L₅ + 2 = 13` is
`100010 · 001001`, obtained from `β(6)` by moving its top digit from `3` to `5` and replacing its
bottom digit `-4` by digits at `-3` and `-6`; the interior digit at `1` is kept. -/
example (S : Finset ℤ) (hS : IsBasePhiExpansion 13 S) : S = {5, 1, -3, -6} := by
  have h := (basePhi_recursive_structure 2 {3, 1, -4} S).1 le_rfl 2 (by decide) (by decide)
    (by simpa [lucasNumber_values] using isBasePhiExpansion_six)
    (by simpa [lucasNumber_values] using hS)
  rw [h.2.2.2.2]
  decide

/-- Part (K) at `n = 2`, `k = 1`: every base phi expansion of `L₅ + L₃ + 1 = 16` is
`101000 · 100001`, obtained from `β(5)` by adding digits at `5` and `-6` and removing the bottom
digit `-4`. -/
example (S : Finset ℤ) (hS : IsBasePhiExpansion 16 S) : S = {5, 3, -1, -6} := by
  have h := (basePhi_recursive_structure 2 {3, -1, -4} S).2.1 le_rfl 1 le_rfl (by decide)
    (by simpa [lucasNumber_values] using isBasePhiExpansion_five)
    (by simpa [lucasNumber_values] using hS)
  rw [h.2.2.2.2]
  decide

/-- Part (J) at `n = 2`, `k = 1`: every base phi expansion of `L₅ + L₂ + 1 = 15` is
`100101 · 001001`, obtained from `β(4)` by replacing its bottom digit `-2` by digits at `5`, `-3`
and `-6`. -/
example (S : Finset ℤ) (hS : IsBasePhiExpansion 15 S) : S = {5, 2, 0, -3, -6} := by
  have h := (basePhi_recursive_structure 2 {2, 0, -2} S).2.2 le_rfl 1 (by decide)
    (by simpa [lucasNumber_values] using isBasePhiExpansion_four)
    (by simpa [lucasNumber_values] using hS)
  rw [h.2.2.2.2]
  decide

/-- The range `k + 1 ≤ L₂ = 3` of part (I) at `n = 2` cannot be widened to `k = 3`:
`β(L₃ + 3) = β(7) = 10000 · 0001` has no digit `1` at position `2 * 2 - 1 = 3`. -/
example : IsBasePhiExpansion (lucasNumber (2 * 2 - 1) + 3) {4, -4} ∧
    (2 * 2 - 1 : ℤ) ∉ ({4, -4} : Finset ℤ) := by
  refine ⟨⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩, by decide⟩
  rw [basePhiValue_eq_sum, Finset.sum_pair (by decide), zpow_ofNat, zpow_neg, zpow_ofNat,
    ← inv_pow, inv_goldenRatio_eq, show lucasNumber (2 * 2 - 1) + 3 = 7 by decide]
  push_cast
  linear_combination (2 * φ ^ 2 - 2 * φ + 6) * Real.goldenRatio_sq

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructure
