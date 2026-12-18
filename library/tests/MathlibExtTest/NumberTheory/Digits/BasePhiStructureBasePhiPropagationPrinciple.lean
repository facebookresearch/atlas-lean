/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiPropagationPrinciple
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers

/-!
# Tests for the propagation principle for base phi expansions

The occurrence corollary reduces any central eight-letter block to a witness from `0` through
`17`. Concrete expansions of `18`, `19` and `20` exercise zero, units and fractional digits,
using the letter `2` for digit zero.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Lemma 2 (a).
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiPropagationPrinciple

open MetaMathlibExt

private theorem small_witness (w : List ℕ) (hw : w.length = 8) (N : ℕ) (S : Finset ℤ)
    (hS : IsBasePhiExpansion N S) (hblock : HasDigitBlock S 3 w) :
    ∃ m ≤ 17, ∃ T, IsBasePhiExpansion m T ∧ HasDigitBlock T 3 w := by
  by_contra! h
  exact basePhi_propagation_principle w hw h N S hS hblock

private theorem expansions :
    IsBasePhiExpansion 18 {6, -6} ∧ IsBasePhiExpansion 19 {6, 0, -6} ∧
      IsBasePhiExpansion 20 {6, 1, -2, -6} := by
  have hp : φ ^ (6 : ℤ) + φ ^ (-6 : ℤ) = 18 := by
    simpa only [Int.reduceMul, Int.reduceNeg, Nat.reduceMul,
      show lucasNumber 6 = 18 by decide, Nat.cast_ofNat] using
      BasePhiLucasPowers.pair_value 3
  have ht : φ + φ ^ (-2 : ℤ) = 2 := by
    simpa only [basePhiValue, Finset.sum_pair (by decide : (1 : ℤ) ≠ -2), zpow_one] using
      basePhiValue_one_neg_two
  refine ⟨⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩,
    ⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩,
    ⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩⟩
  · simpa only [basePhiValue, Finset.sum_pair (by decide : (6 : ℤ) ≠ -6), Nat.cast_ofNat] using hp
  · rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_pair (by decide), zpow_zero]
    norm_num only [Nat.cast_ofNat]
    linarith
  · rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), zpow_one]
    norm_num only [Nat.cast_ofNat]
    linarith

example : ∃ m ≤ 17, ∃ T, IsBasePhiExpansion m T ∧
    HasDigitBlock T 3 [2, 2, 2, 2, 2, 2, 2, 2] := by
  exact small_witness _ (by decide) 18 {6, -6} expansions.1 (by simp [HasDigitBlock])

example : ∃ m ≤ 17, ∃ T, IsBasePhiExpansion m T ∧
    HasDigitBlock T 3 [2, 2, 2, 1, 2, 2, 2, 2] := by
  exact small_witness _ (by decide) 19 {6, 0, -6} expansions.2.1 (by simp [HasDigitBlock])

example : ∃ m ≤ 17, ∃ T, IsBasePhiExpansion m T ∧
    HasDigitBlock T 3 [2, 2, 1, 2, 2, 1, 2, 2] := by
  exact small_witness _ (by decide) 20 {6, 1, -2, -6} expansions.2.2 (by simp [HasDigitBlock])

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiPropagationPrinciple
