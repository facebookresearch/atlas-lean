/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaByExponent
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for splitting sums of the higher `a`-number indicator

With `p = 5` and `d = 4`, the index `5` contributes to `δ` and vanishes in `δ₀`.
The tests check both sum equalities with nonzero totals at `x = 1` and `x = 5 / 2`.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Lemma 8 (`integers-2026-A78-lem-8`).
-/

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaByExponent

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma delta_zero_values :
    higherANumberDelta 5 4 3 = 0 ∧ higherANumberDelta 5 4 4 = 0 ∧
      higherANumberDelta 5 4 6 = 0 ∧ higherANumberDelta 5 4 8 = 0 ∧
      higherANumberDelta 5 4 9 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    apply (higherANumberDelta_eq_zero_iff 5 4 _).mpr <;>
    refine ⟨0, by simp, ?_⟩ <;>
    norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]

private lemma delta_seven : higherANumberDelta 5 4 7 = 1 := by
  apply (higherANumberDelta_eq_one_iff 5 4 (by decide) (by decide)).mp
  norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]

/-- The divisible index `5` has a nonzero indicator, whereas its modified indicator vanishes. -/
public theorem divisible_contribution :
    higherANumberDelta 5 4 5 = 1 ∧ higherANumberDeltaZero 5 4 5 = 0 ∧
      higherANumberDeltaZero 5 4 1 = 1 ∧ higherANumberDeltaZero 5 4 2 = 0 := by
  have h := (higherANumberDelta_periodicity 5 4 (by decide)).1 1 1
  norm_num only [pow_one, mul_one] at h
  rw [h, higherANumberDelta_five_four.1,
    higherANumberDeltaZero_eq_zero_of_dvd (dvd_refl 5),
    higherANumberDeltaZero_eq_of_not_dvd (by decide : ¬ 5 ∣ 1),
    higherANumberDeltaZero_eq_of_not_dvd (by decide : ¬ 5 ∣ 2),
    higherANumberDelta_five_four.1, higherANumberDelta_five_four.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Both exponent sums agree with the nonzero total at `x = 1` and `n = 1`. -/
public theorem sum_at_one :
    (∑ i ∈ Icc 1 5, higherANumberDelta 5 4 i) = 2 ∧
      (∑ e ∈ range 2, ∑ i ∈ (Icc 1 (5 ^ e)).filter (fun i => ¬ 5 ∣ i),
        higherANumberDelta 5 4 i) = 2 ∧
      (∑ e ∈ range 2, ∑ i ∈ Icc 1 (5 ^ e), higherANumberDeltaZero 5 4 i) = 2 := by
  have htotal : (∑ i ∈ Icc 1 5, higherANumberDelta 5 4 i) = 2 := by
    norm_num [sum_Icc_succ_top, higherANumberDelta_five_four.1,
      higherANumberDelta_five_four.2, delta_zero_values.1, delta_zero_values.2.1,
      divisible_contribution.1]
  have h := sum_higherANumberDelta_by_exponent 5 4 (by decide) (x := 1) (by norm_num) 1
  simp only [div_one, ← Nat.cast_pow, Nat.floor_natCast, pow_one] at h
  exact ⟨htotal, h.1.symm.trans htotal, h.2.symm.trans (h.1.symm.trans htotal)⟩

/-- Both equalities also hold with a nonintegral scaling factor and two prime powers. -/
public theorem sum_at_fraction :
    (∑ i ∈ Icc 1 10, higherANumberDelta 5 4 i) = 3 ∧
      (∑ e ∈ range 3, ∑ i ∈ (Icc 1 ⌊(5 : ℚ) ^ e / (5 / 2)⌋₊).filter
        (fun i => ¬ 5 ∣ i), higherANumberDelta 5 4 i) = 3 ∧
      (∑ e ∈ range 3, ∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ e / (5 / 2)⌋₊,
        higherANumberDeltaZero 5 4 i) = 3 := by
  have hten : higherANumberDelta 5 4 10 = 0 := by
    have h := (higherANumberDelta_periodicity 5 4 (by decide)).1 2 1
    norm_num only [pow_one, Nat.reduceMul] at h
    exact h.trans higherANumberDelta_five_four.2
  have htotal : (∑ i ∈ Icc 1 10, higherANumberDelta 5 4 i) = 3 := by
    norm_num [sum_Icc_succ_top, higherANumberDelta_five_four.1,
      higherANumberDelta_five_four.2, delta_zero_values.1, delta_zero_values.2.1,
      delta_zero_values.2.2.1, delta_zero_values.2.2.2.1, delta_zero_values.2.2.2.2,
      divisible_contribution.1, delta_seven, hten]
  have h := sum_higherANumberDelta_by_exponent 5 4 (by decide)
    (x := 5 / 2) (by norm_num) 2
  have hbound : ⌊((5 : ℕ) : ℚ) ^ (2 : ℕ) / (5 / 2)⌋₊ = 10 := by norm_num
  rw [hbound] at h
  exact ⟨htotal, h.1.symm.trans htotal, h.2.symm.trans (h.1.symm.trans htotal)⟩

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaByExponent
