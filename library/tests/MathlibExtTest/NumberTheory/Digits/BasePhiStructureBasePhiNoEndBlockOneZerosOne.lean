/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoEndBlockOneZerosOne
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `basePhi_no_end_block_one_zeros_one`

Corollaries of the theorem on concrete supports that do have an end block $1\,0^{2m}\,1$: such a
support is never a base phi expansion, so its value is not a natural number. The last example shows
that the parity of the number of zeros matters: the block $1\,0^3\,1$ does occur, in the base phi
expansion $10001 \cdot 0001$ of $8$.
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNoEndBlockOneZerosOne

open MetaMathlibExt

/-- For `m = 2`: the Bergman support `{5, 0}` (the expansion `100001`) has value `φ ^ 5 + 1`, which
is not a natural number. -/
example (N : ℕ) : φ ^ (5 : ℤ) + 1 ≠ N := by
  intro h
  refine basePhi_no_end_block_one_zeros_one 2 le_rfl N {5, 0}
    ⟨by unfold IsBergmanExpansion; decide, ?_⟩ ?_
  · rw [basePhiValue, Finset.sum_pair (by decide), zpow_zero, h]
  · simp [HasDigitBlock]

/-- For `m = 3`, with digits above the block and a negative part: the Bergman support
`{9, 7, 0, -2, -5}` is not a base phi expansion of any natural number. -/
example (N : ℕ) : ¬ IsBasePhiExpansion N {9, 7, 0, -2, -5} := fun hS =>
  basePhi_no_end_block_one_zeros_one 3 (by norm_num) N _ hS (by simp [HasDigitBlock])

/-- A general corollary: if a base phi expansion has digits `1` at the positions `2m + 1` and `0`
with `m ≥ 2`, then it also has a digit `1` at one of the positions `1, …, 2m`. -/
example (m : ℕ) (hm : 2 ≤ m) (N : ℕ) (S : Finset ℤ) (hS : IsBasePhiExpansion N S)
    (htop : (2 * m + 1 : ℤ) ∈ S) (h0 : (0 : ℤ) ∈ S) :
    ∃ i ∈ S, 1 ≤ i ∧ i ≤ 2 * m := by
  by_contra hno
  push Not at hno
  refine basePhi_no_end_block_one_zeros_one m hm N S hS ?_
  rw [List.cons_append, hasDigitBlock_cons]
  refine ⟨iff_of_true htop rfl, ?_⟩
  have key : ∀ n : ℕ, n ≤ 2 * m →
      HasDigitBlock S (n : ℤ) (List.replicate n 0 ++ [1]) := by
    intro n
    induction n with
    | zero => simpa [HasDigitBlock] using h0
    | succ n ih =>
      intro hn
      rw [List.replicate_succ, List.cons_append, hasDigitBlock_cons]
      refine ⟨?_, by simpa using ih (by omega)⟩
      have hnot := fun h => (hno ((n : ℤ) + 1) h (by omega)).not_ge (by omega)
      simpa using hnot
  simpa using key (2 * m) le_rfl

/-- The parity of the number of zeros matters: `{4, 0, -4}` (the expansion `10001·0001`) is the
base phi expansion of `8`, and it has the end block `1 0 0 0 1` with three zeros. -/
example : IsBasePhiExpansion 8 {4, 0, -4} ∧ HasDigitBlock {4, 0, -4} 4 [1, 0, 0, 0, 1] := by
  refine ⟨⟨by unfold IsBergmanExpansion; decide, ?_⟩, by simp [HasDigitBlock]⟩
  rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_pair (by decide), zpow_zero,
    zpow_neg, zpow_ofNat, ← inv_pow, Real.inv_goldenRatio, Nat.cast_ofNat]
  linear_combination (φ ^ 2 + φ + 2) * Real.goldenRatio_sq +
    (ψ ^ 2 + ψ + 2) * Real.goldenConj_sq + 3 * Real.goldenRatio_add_goldenConj

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNoEndBlockOneZerosOne
