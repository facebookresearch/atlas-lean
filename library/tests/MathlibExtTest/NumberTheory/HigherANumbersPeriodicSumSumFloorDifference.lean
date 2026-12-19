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
# Tests for the difference of the tower floor sums

Concrete instances of `sum_floor_difference` with nonintegral tower ratios and with `p = 2`.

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

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference
