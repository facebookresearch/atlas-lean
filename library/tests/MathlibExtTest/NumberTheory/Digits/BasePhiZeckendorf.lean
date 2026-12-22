/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiZeckendorf

/-!
# Tests for the Zeckendorf embedding

The first Beatty term is 5. It must not be counted at 5, but must be counted at 6.
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiZeckendorf

open MetaMathlibExt
open scoped goldenRatio

private theorem first_terms (N : ℕ) (hN : N ≤ 6) :
    (Finset.Icc 1 N).filter (fun n => generalizedBeatty 3 1 1 n < N) =
      if N = 6 then {1} else ∅ := by
  ext n
  have hf : (n : ℤ) ≤ ⌊(n : ℝ) * φ⌋ := by
    rw [Int.le_floor, Int.cast_natCast]
    exact le_mul_of_one_le_right (by positivity) Real.one_lt_goldenRatio.le
  rw [Finset.mem_filter, Finset.mem_Icc, generalizedBeatty, one_mul]
  split
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn, _⟩, hlt⟩
      omega
    · rintro rfl
      have : ⌊φ⌋ < 2 := Int.floor_lt.mpr (by simpa using Real.goldenRatio_lt_two)
      rw [Nat.cast_one, one_mul]
      omega
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨⟨hn, _⟩, hlt⟩
    omega

example (S : Finset ℤ) (hS : IsBasePhiExpansion 0 S) : S.filter (0 ≤ ·) = ∅ := by
  rw [basePhi_positive_part_eq_zeckendorf 0 S hS]
  simp

example (S : Finset ℤ) (hS : IsBasePhiExpansion 4 S) : S.filter (0 ≤ ·) = {0, 2} := by
  have hz : Nat.zeckendorf 4 = [4, 2] :=
    Nat.zeckendorf_sum_fib (l := [4, 2]) (by norm_num [List.IsZeckendorfRep])
  rw [basePhi_positive_part_eq_zeckendorf 4 S hS, first_terms 4 (by decide)]
  simp only [show (4 : ℕ) ≠ 6 by decide, ↓reduceIte, Finset.card_empty, Nat.add_zero, hz]
  decide

example (S : Finset ℤ) (hS : IsBasePhiExpansion 5 S) : S.filter (0 ≤ ·) = {3} := by
  have hz : Nat.zeckendorf 5 = [5] :=
    Nat.zeckendorf_sum_fib (l := [5]) (by norm_num [List.IsZeckendorfRep])
  rw [basePhi_positive_part_eq_zeckendorf 5 S hS, first_terms 5 (by decide)]
  simp only [show (5 : ℕ) ≠ 6 by decide, ↓reduceIte, Finset.card_empty, Nat.add_zero, hz]
  decide

example (S : Finset ℤ) (hS : IsBasePhiExpansion 6 S) : S.filter (0 ≤ ·) = {1, 3} := by
  have hz : Nat.zeckendorf (6 + 1) = [5, 3] :=
    Nat.zeckendorf_sum_fib (l := [5, 3]) (by norm_num [List.IsZeckendorfRep])
  rw [basePhi_positive_part_eq_zeckendorf 6 S hS, first_terms 6 le_rfl]
  simp only [↓reduceIte, Finset.card_singleton, hz]
  decide

end MathlibExtTest.NumberTheory.Digits.BasePhiZeckendorf
