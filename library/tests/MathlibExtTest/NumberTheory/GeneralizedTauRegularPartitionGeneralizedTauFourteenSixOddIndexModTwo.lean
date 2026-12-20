/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.Partition.Counting
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand
import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauFourteenSixOddIndexModTwo

namespace MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauFourteenSixOddIndexModTwo

open MetaMathlibExt
open PowerSeries

-- Coefficients of Euler's product at degrees 1 and 2.
private theorem coeff_pentagonal_one : coeff 1 (pentagonalSeries ℤ) = -1 := by
  simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1

private theorem coeff_pentagonal_two : coeff 2 (pentagonalSeries ℤ) = -1 := by
  simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-1)

-- 3 is not a pentagonal number.
private theorem three_not_mem_range_pentagonal : (3 : ℕ) ∉ Set.range pentagonal := by
  rintro ⟨r, hr⟩
  have hle : pentagonal r ≤ 3 := by omega
  have hmem := mem_Icc_of_pentagonal_le hle
  rw [Finset.mem_Icc] at hmem
  obtain ⟨hlo, hhi⟩ := hmem
  simp only [Nat.cast_ofNat] at hlo hhi
  interval_cases r <;> exact absurd hr (by simp [pentagonal_def])

-- 4 is not a pentagonal number.
private theorem four_not_mem_range_pentagonal : (4 : ℕ) ∉ Set.range pentagonal := by
  rintro ⟨r, hr⟩
  have hle : pentagonal r ≤ 4 := by omega
  have hmem := mem_Icc_of_pentagonal_le hle
  rw [Finset.mem_Icc] at hmem
  obtain ⟨hlo, hhi⟩ := hmem
  simp only [Nat.cast_ofNat] at hlo hhi
  interval_cases r <;> exact absurd hr (by simp [pentagonal_def])

private theorem coeff_pentagonal_three : coeff 3 (pentagonalSeries ℤ) = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ three_not_mem_range_pentagonal

private theorem coeff_pentagonal_four : coeff 4 (pentagonalSeries ℤ) = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ four_not_mem_range_pentagonal

-- Constant and linear coefficients of powers of Euler's product.
private theorem coeff_zero_pow_pentagonal (j : ℕ) :
    coeff 0 (pentagonalSeries ℤ ^ j) = 1 := by
  simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]

private theorem coeff_one_pow_pentagonal (j : ℕ) :
    coeff 1 (pentagonalSeries ℤ ^ j) = -(j : ℤ) := by
  simp [coeff_one_pow, coeff_pentagonal_one, constantCoeff_pentagonalSeries_int]

private theorem antidiagonal_two :
    Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by
  decide

private theorem antidiagonal_three :
    Finset.antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} := by
  decide

private theorem antidiagonal_four :
    Finset.antidiagonal (4 : ℕ) = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by
  decide

-- Quadratic coefficients of small powers.
private theorem coeff_two_pow_two : coeff 2 (pentagonalSeries ℤ ^ 2) = -1 := by
  rw [pow_two, coeff_mul, antidiagonal_two]
  norm_num [coeff_pentagonal_one, coeff_pentagonal_two, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_pentagonalSeries_int]

private theorem coeff_two_pow_three : coeff 2 (pentagonalSeries ℤ ^ 3) = 0 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, coeff_mul, antidiagonal_two]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_two,
    coeff_pentagonal_one, coeff_pentagonal_two, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_pentagonalSeries_int]

private theorem coeff_two_pow_four : coeff 2 (pentagonalSeries ℤ ^ 4) = 2 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul, antidiagonal_two]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_two]

private theorem coeff_two_pow_seven : coeff 2 (pentagonalSeries ℤ ^ 7) = 14 := by
  rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, coeff_mul, antidiagonal_two]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_four,
    coeff_two_pow_three]

private theorem coeff_two_pow_fourteen : coeff 2 (pentagonalSeries ℤ ^ 14) = 77 := by
  rw [show (14 : ℕ) = 7 + 7 by rfl, pow_add, coeff_mul, antidiagonal_two]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_seven]

private theorem coeff_two_pow_six : coeff 2 (pentagonalSeries ℤ ^ 6) = 9 := by
  rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, coeff_mul, antidiagonal_two]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_three]

-- Cubic coefficients.
private theorem coeff_three_pow_two : coeff 3 (pentagonalSeries ℤ ^ 2) = 2 := by
  rw [pow_two, coeff_mul, antidiagonal_three]
  norm_num [coeff_pentagonal_one, coeff_pentagonal_two, coeff_pentagonal_three,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]

private theorem coeff_three_pow_three : coeff 3 (pentagonalSeries ℤ ^ 3) = 5 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, coeff_mul, antidiagonal_three]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_two,
    coeff_three_pow_two, coeff_pentagonal_one, coeff_pentagonal_two, coeff_pentagonal_three,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]

private theorem coeff_three_pow_four : coeff 3 (pentagonalSeries ℤ ^ 4) = 8 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul, antidiagonal_three]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_two,
    coeff_three_pow_two]

private theorem coeff_three_pow_seven : coeff 3 (pentagonalSeries ℤ ^ 7) = 7 := by
  rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, coeff_mul, antidiagonal_three]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_four,
    coeff_three_pow_four, coeff_two_pow_three, coeff_three_pow_three]

-- Quartic coefficients.
private theorem coeff_four_pow_two : coeff 4 (pentagonalSeries ℤ ^ 2) = 1 := by
  rw [pow_two, coeff_mul, antidiagonal_four]
  norm_num [coeff_pentagonal_one, coeff_pentagonal_two, coeff_pentagonal_three,
    coeff_pentagonal_four, coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]

private theorem coeff_four_pow_three : coeff 4 (pentagonalSeries ℤ ^ 3) = 0 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, coeff_mul, antidiagonal_four]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_two,
    coeff_three_pow_two, coeff_four_pow_two, coeff_pentagonal_one, coeff_pentagonal_two,
    coeff_pentagonal_three, coeff_pentagonal_four, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_pentagonalSeries_int]

private theorem coeff_four_pow_four : coeff 4 (pentagonalSeries ℤ ^ 4) = -5 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul, antidiagonal_four]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_two,
    coeff_three_pow_two, coeff_four_pow_two]

private theorem coeff_four_pow_seven : coeff 4 (pentagonalSeries ℤ ^ 7) = -49 := by
  rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, coeff_mul, antidiagonal_four]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_four,
    coeff_three_pow_four, coeff_four_pow_four, coeff_two_pow_three, coeff_three_pow_three,
    coeff_four_pow_three]

private theorem coeff_four_pow_six : coeff 4 (pentagonalSeries ℤ ^ 6) = -30 := by
  rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, coeff_mul, antidiagonal_four]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_three,
    coeff_three_pow_three, coeff_four_pow_three]

private theorem coeff_four_pow_fourteen : coeff 4 (pentagonalSeries ℤ ^ 14) = 0 := by
  rw [show (14 : ℕ) = 7 + 7 by rfl, pow_add, coeff_mul, antidiagonal_four]
  norm_num [coeff_zero_pow_pentagonal, coeff_one_pow_pentagonal, coeff_two_pow_seven,
    coeff_three_pow_seven, coeff_four_pow_seven]

-- Values of `τ₁₄` and `τ₆` at odd indices 3 and 5.
private theorem tau_fourteen_three : generalizedTau 14 3 = 77 := by
  change generalizedTau ((14 : ℕ) : ℤ) (2 + 1) = 77
  rw [generalizedTau_natCast, coeff_succ_X_mul]
  exact coeff_two_pow_fourteen

private theorem tau_fourteen_five : generalizedTau 14 5 = 0 := by
  change generalizedTau ((14 : ℕ) : ℤ) (4 + 1) = 0
  rw [generalizedTau_natCast, coeff_succ_X_mul]
  exact coeff_four_pow_fourteen

private theorem tau_six_three : generalizedTau 6 3 = 9 := by
  change generalizedTau ((6 : ℕ) : ℤ) (2 + 1) = 9
  rw [generalizedTau_natCast, coeff_succ_X_mul]
  exact coeff_two_pow_six

private theorem tau_six_five : generalizedTau 6 5 = -30 := by
  change generalizedTau ((6 : ℕ) : ℤ) (4 + 1) = -30
  rw [generalizedTau_natCast, coeff_succ_X_mul]
  exact coeff_four_pow_six

-- The only partition of `1` is `8`-regular.
private theorem card_eight_regular_one :
    (Nat.Partition.restricted 1 (¬ 8 ∣ ·)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨default, ?_⟩
  ext x
  simp [Nat.Partition.restricted, Subsingleton.elim x default]

private def pairOfOnes : Nat.Partition 2 :=
  ⟨{1, 1}, by simp, by decide⟩

-- The two distinct partitions exhaust the fintype: there are only two compositions of 2.
private theorem partitions_two :
    (Finset.univ : Finset (Nat.Partition 2)) = {Nat.Partition.indiscrete 2, pairOfOnes} := by
  apply Finset.eq_of_superset_of_card_ge (Finset.subset_univ _)
  have hcard := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := 2))
  rw [composition_card] at hcard
  rw [Finset.card_pair_eq_two_iff.mpr (by decide)]
  exact hcard

-- Both partitions of `2` are `8`-regular.
private theorem card_eight_regular_two :
    (Nat.Partition.restricted 2 (¬ 8 ∣ ·)).card = 2 := by
  rw [Nat.Partition.restricted, partitions_two]
  decide

-- Client of part (a) at `n = 1`.
example : generalizedTau 14 3 ≡ ((Nat.Partition.restricted 1 (¬ 8 ∣ ·)).card : ℤ) [ZMOD 2] := by
  have h := (generalizedTau_fourteen_six_odd_index_mod_two 1 (by decide)).1
  rw [show 2 * 1 + 1 = 3 by norm_num] at h
  exact h

-- Independent check of part (a) at `n = 1`: both sides are odd.
example : generalizedTau 14 3 ≡ ((Nat.Partition.restricted 1 (¬ 8 ∣ ·)).card : ℤ) [ZMOD 2] := by
  rw [tau_fourteen_three, card_eight_regular_one]
  decide

-- Client of part (a) at `n = 2`.
example : generalizedTau 14 5 ≡ ((Nat.Partition.restricted 2 (¬ 8 ∣ ·)).card : ℤ) [ZMOD 2] := by
  have h := (generalizedTau_fourteen_six_odd_index_mod_two 2 (by decide)).1
  rw [show 2 * 2 + 1 = 5 by norm_num] at h
  exact h

-- Independent check of part (a) at `n = 2`: both sides are even.
example : generalizedTau 14 5 ≡ ((Nat.Partition.restricted 2 (¬ 8 ∣ ·)).card : ℤ) [ZMOD 2] := by
  rw [tau_fourteen_five, card_eight_regular_two]
  decide

-- Client of part (b) at `n = 1`.
example : Odd (generalizedTau 6 3) ↔ ∃ m : ℕ, 1 = m * (m + 1) / 2 := by
  have h := (generalizedTau_fourteen_six_odd_index_mod_two 1 (by decide)).2
  rw [show 2 * 1 + 1 = 3 by norm_num] at h
  exact h

-- Independent check of part (b) at `n = 1`: `9` is odd and `1` is triangular.
example : Odd (generalizedTau 6 3) ↔ ∃ m : ℕ, 1 = m * (m + 1) / 2 := by
  rw [tau_six_three]
  constructor
  · intro _; exact ⟨1, by decide⟩
  · intro _; exact ⟨4, by norm_num⟩

-- Corollary of part (b) at `n = 2`: `-30` is even, so `2` is not triangular.
example : ¬ ∃ m : ℕ, 2 = m * (m + 1) / 2 := by
  have h := (generalizedTau_fourteen_six_odd_index_mod_two 2 (by decide)).2
  rw [show 2 * 2 + 1 = 5 by norm_num, tau_six_five] at h
  have hneg : ¬ Odd (-30 : ℤ) := by rintro ⟨k, hk⟩; omega
  exact mt h.mpr hneg

end MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauFourteenSixOddIndexModTwo
