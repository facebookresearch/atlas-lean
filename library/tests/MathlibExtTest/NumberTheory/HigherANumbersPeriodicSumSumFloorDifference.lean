/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference
import Mathlib.Tactic.NormNum.GCD

/-!
# Tests for the floor sums and their difference for the tower ratios

Concrete instances of `sum_floor_difference` with nonintegral tower ratios and with `p = 2`.
Instances of `sum_pow_sub_floor` at `p = 5`: the sum for `x = 3/2` and `n = 1`, the period `2`
of the correction for `x = 3/2`, and, for `x = 5/2`, a correction whose delay `1` is needed.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 3 (`integers-2026-A78-cor-3`).
-/

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference

example :
    ∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / towerTau 5 4⌋₊,
        ((5 : ℚ) ^ 1 - ⌊towerTau 5 4 * i⌋) -
      ∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 2⌋₊,
        ((5 : ℚ) ^ 1 - ⌊towerGamma 5 4 2 * i⌋) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hval : padicValNat 5 2 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2)]
  calc
    _ = 1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 2)⁻¹) * (5 : ℚ) ^ (2 * 1) +
        1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 2)⁻¹) *
          (1 - 1 / (tauDen 5 4 : ℚ)) * (5 : ℚ) ^ 1 +
        (floorSumCorrection 5 (towerTau 5 4) 1 -
          floorSumCorrection 5 (towerGamma 5 4 2) 1) :=
      sum_floor_difference 5 4 (by norm_num) 2 1
    _ = 5 := by
      norm_num only [towerTau, towerGamma, tauDen]
      norm_num only [floorSumCorrection, primeToPDen, hval]
      simp only [Int.fract]
      norm_num [← Int.floor_toNat]

example :
    ∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 2 / towerTau 5 4⌋₊,
        ((5 : ℚ) ^ 2 - ⌊towerTau 5 4 * i⌋) -
      ∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 2 / towerGamma 5 4 2⌋₊,
        ((5 : ℚ) ^ 2 - ⌊towerGamma 5 4 2 * i⌋) = 121 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hval : padicValNat 5 2 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2)]
  calc
    _ = 1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 2)⁻¹) * (5 : ℚ) ^ (2 * 2) +
        1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 2)⁻¹) *
          (1 - 1 / (tauDen 5 4 : ℚ)) * (5 : ℚ) ^ 2 +
        (floorSumCorrection 5 (towerTau 5 4) 2 -
          floorSumCorrection 5 (towerGamma 5 4 2) 2) :=
      sum_floor_difference 5 4 (by norm_num) 2 2
    _ = 121 := by
      norm_num only [towerTau, towerGamma, tauDen]
      norm_num only [floorSumCorrection, primeToPDen, hval]
      simp only [Int.fract]
      norm_num [← Int.floor_toNat]

example :
    ∑ i ∈ Icc 1 ⌊(7 : ℚ) ^ 1 / towerTau 7 6⌋₊,
        ((7 : ℚ) ^ 1 - ⌊towerTau 7 6 * i⌋) -
      ∑ i ∈ Icc 1 ⌊(7 : ℚ) ^ 1 / towerGamma 7 6 2⌋₊,
        ((7 : ℚ) ^ 1 - ⌊towerGamma 7 6 2 * i⌋) = 12 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hval : padicValNat 7 3 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 3)]
  calc
    _ = 1 / 2 * ((towerTau 7 6)⁻¹ - (towerGamma 7 6 2)⁻¹) * (7 : ℚ) ^ (2 * 1) +
        1 / 2 * ((towerTau 7 6)⁻¹ - (towerGamma 7 6 2)⁻¹) *
          (1 - 1 / (tauDen 7 6 : ℚ)) * (7 : ℚ) ^ 1 +
        (floorSumCorrection 7 (towerTau 7 6) 1 -
          floorSumCorrection 7 (towerGamma 7 6 2) 1) :=
      sum_floor_difference 7 6 (by norm_num) 2 1
    _ = 12 := by
      norm_num only [towerTau, towerGamma, tauDen]
      norm_num only [floorSumCorrection, primeToPDen, hval]
      simp only [Int.fract]
      norm_num [← Int.floor_toNat]
      rw [show Icc (1 : ℕ) 2 = {1, 2} by decide]
      norm_num only [sum_insert, sum_singleton, mem_singleton]

example :
    ∑ i ∈ Icc 1 ⌊(2 : ℚ) ^ 3 / towerTau 2 1⌋₊,
        ((2 : ℚ) ^ 3 - ⌊towerTau 2 1 * i⌋) -
      ∑ i ∈ Icc 1 ⌊(2 : ℚ) ^ 3 / towerGamma 2 1 2⌋₊,
        ((2 : ℚ) ^ 3 - ⌊towerGamma 2 1 2 * i⌋) = 4 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hval : padicValNat 2 1 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 1)]
  calc
    _ = 1 / 2 * ((towerTau 2 1)⁻¹ - (towerGamma 2 1 2)⁻¹) * (2 : ℚ) ^ (2 * 3) +
        1 / 2 * ((towerTau 2 1)⁻¹ - (towerGamma 2 1 2)⁻¹) *
          (1 - 1 / (tauDen 2 1 : ℚ)) * (2 : ℚ) ^ 3 +
        (floorSumCorrection 2 (towerTau 2 1) 3 -
          floorSumCorrection 2 (towerGamma 2 1 2) 3) :=
      sum_floor_difference 2 1 (by norm_num) 2 3
    _ = 4 := by
      norm_num only [towerTau, towerGamma, tauDen]
      norm_num only [floorSumCorrection, primeToPDen, hval]
      simp only [Int.fract]
      norm_num [← Int.floor_toNat]

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- `v_5(3/2) = 0`.
private lemma padicValRat_three_halves : padicValRat 5 (3 / 2) = 0 := by
  have hnum : (3 / 2 : ℚ).num = 3 := Rat.num_div_eq_of_coprime (by norm_num) (by decide)
  have hden : (3 / 2 : ℚ).den = 2 := by
    have hd : ((3 / 2 : ℚ).den : ℤ) = 2 := Rat.den_div_eq_of_coprime (by norm_num) (by decide)
    omega
  have h3 : multiplicity (5 : ℕ) 3 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  have h2 : multiplicity (5 : ℕ) 2 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  norm_num [padicValRat_def, padicValInt, hnum, hden, h3, h2]

-- At `p = 5`, `x = 3/2` and `n = 1` the sum is `(5 - 1) + (5 - 3) + (5 - 4) = 7`.
example : ∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / (3 / 2)⌋₊, ((5 : ℚ) ^ 1 - ⌊(3 / 2 : ℚ) * i⌋) = 7 := by
  have hval : padicValNat 5 2 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2)]
  have h := (sum_pow_sub_floor 5 (by norm_num) padicValRat_three_halves.ge).1 1
  simp only [Nat.cast_ofNat] at h
  rw [h]
  norm_num only [floorSumCorrection, primeToPDen, hval]
  simp only [Int.fract]
  norm_num [← Int.floor_toNat]

-- At `p = 5` and `x = 3/2`, `x⁻¹ = 2/3` has period `2` and delay `0`, so the correction has
-- period `2` from `n = 0` on.
example (n : ℕ) : floorSumCorrection 5 (3 / 2) (n + 2) = floorSumCorrection 5 (3 / 2) n := by
  have hinv : (3 / 2 : ℚ)⁻¹ = 2 / 3 := by norm_num
  have hden : primeToPDen 5 (2 / 3) = 3 := by
    have hd : (2 / 3 : ℚ).den = 3 := by
      have hd : ((2 / 3 : ℚ).den : ℤ) = 3 := Rat.den_div_eq_of_coprime (by norm_num) (by decide)
      omega
    have h3 : multiplicity (5 : ℕ) 3 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
    norm_num [primeToPDen, Nat.padicValNat_def, hd, h3]
  have hL : basePPeriod 5 (2 / 3) = 2 := by
    unfold basePPeriod
    rw [hden]
    exact orderOf_eq_prime (by decide) (by decide)
  have hD : basePDelay 5 (2 / 3) = 0 := by
    have h : padicValRat 5 (2 / 3) = 0 := by
      rw [← hinv, padicValRat.inv, padicValRat_three_halves, neg_zero]
    simp [basePDelay, h]
  have h := (sum_pow_sub_floor 5 (by norm_num) padicValRat_three_halves.ge).2 n
    (by rw [hinv, hD]; positivity)
  rwa [hinv, hL] at h

-- At `p = 5` and `x = 5/2`, `x⁻¹ = 2/5` has period `1` and delay `1`. The correction is `0` at
-- `n = 1` and `n = 2`, but `1/5` at `n = 0`, below the delay.
example : floorSumCorrection 5 (5 / 2) 2 = floorSumCorrection 5 (5 / 2) 1 ∧
    floorSumCorrection 5 (5 / 2) 0 ≠ floorSumCorrection 5 (5 / 2) 1 := by
  have hinv : (5 / 2 : ℚ)⁻¹ = 2 / 5 := by norm_num
  have hnum : (5 / 2 : ℚ).num = 5 := Rat.num_div_eq_of_coprime (by norm_num) (by decide)
  have hden : (5 / 2 : ℚ).den = 2 := by
    have hd : ((5 / 2 : ℚ).den : ℤ) = 2 := Rat.den_div_eq_of_coprime (by norm_num) (by decide)
    omega
  have hden' : (2 / 5 : ℚ).den = 5 := by
    have hd : ((2 / 5 : ℚ).den : ℤ) = 5 := Rat.den_div_eq_of_coprime (by norm_num) (by decide)
    omega
  have h5 : multiplicity (5 : ℕ) 5 = 1 := Nat.Prime.multiplicity_self
  have h2 : multiplicity (5 : ℕ) 2 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  have hv : padicValRat 5 (5 / 2) = 1 := by
    norm_num [padicValRat_def, padicValInt, hnum, hden, h5, h2]
  have hL : basePPeriod 5 (2 / 5) = 1 := by
    have hp : primeToPDen 5 (2 / 5) = 1 := by
      norm_num [primeToPDen, Nat.padicValNat_def, hden', h5]
    unfold basePPeriod
    rw [hp]
    exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
  have hD : basePDelay 5 (2 / 5) = 1 := by
    rw [basePDelay, ← hinv, padicValRat.inv, hv, neg_neg]
  have hval : padicValNat 5 2 = 0 := by
    rw [Nat.padicValNat_def, h2]
  have h := (sum_pow_sub_floor 5 (x := 5 / 2) (by norm_num) (by rw [hv]; norm_num)).2 1
    (by rw [hinv, hD]; norm_num)
  rw [hinv, hL] at h
  refine ⟨h, ?_⟩
  norm_num only [floorSumCorrection, primeToPDen, hden, hval]
  simp only [Int.fract]
  norm_num [← Int.floor_toNat]

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference
