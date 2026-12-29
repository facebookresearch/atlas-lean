/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountLinearCoeffMulPeriod
import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference
import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaEq
import Mathlib.Tactic

/-!
# Tests for the linear coefficient of higher `a`-numbers

For `p = 7`, `d = 6` and `r = 4` the lattice-point count is `9/32 * 7 ^ (2 n) + 1/2 * n - 9/32` for
every `n`. The base-`7` expansion of `γ⁻¹ = 3/16` has period `2`, and the theorem applies with
`L = 2`. The periodic part is constant, so `L = 1` is also a period, but `1/2` is no integer: the
condition that `L` is a multiple of the period of `γ⁻¹` cannot be dropped.

Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 8.
-/

namespace MathlibExtTest.NumberTheory
namespace HigherANumbersPeriodicSumHigherANumberLatticeCountLinearCoeffMulPeriod

open MetaMathlibExt Finset

private instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private lemma tau_eq : towerTau 7 6 = 4 / 3 := by norm_num [towerTau]

private lemma gamma_eq : towerGamma 7 6 4 = 16 / 3 := by norm_num [towerGamma]

private lemma den_tau : (4 / 3 : ℚ).den = 3 := by
  have h := Rat.den_div_eq_of_coprime (a := 4) (b := 3) (by norm_num) (by decide)
  rw [Int.cast_ofNat, Int.cast_ofNat] at h
  exact Int.natCast_inj.mp h

private lemma den_gamma : (16 / 3 : ℚ).den = 3 := by
  have h := Rat.den_div_eq_of_coprime (a := 16) (b := 3) (by norm_num) (by decide)
  rw [Int.cast_ofNat, Int.cast_ofNat] at h
  exact Int.natCast_inj.mp h

private lemma den_gamma_inv : (3 / 16 : ℚ).den = 16 := by
  have h := Rat.den_div_eq_of_coprime (a := 3) (b := 16) (by norm_num) (by decide)
  rw [Int.cast_ofNat, Int.cast_ofNat] at h
  exact Int.natCast_inj.mp h

private lemma tauDen_eq : tauDen 7 6 = 3 := by rw [tauDen, tau_eq, den_tau]

private lemma primeToPDen_of_not_dvd {x : ℚ} (h : ¬ 7 ∣ x.den) : primeToPDen 7 x = x.den := by
  rw [primeToPDen, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd h, pow_zero, Nat.div_one]

/- The digits that decide the rounding. -/
private lemma deltaZero_eq (k : ℕ) : higherANumberDeltaZero 7 6 k =
    if 7 ∣ k then 0 else if (4 * k / 3) % 7 < (28 * k / 3) % 7 then 1 else 0 := by
  by_cases h : 7 ∣ k
  · rw [higherANumberDeltaZero_eq_zero_of_dvd h, ite_eq_left h]
  rw [higherANumberDeltaZero_eq_of_not_dvd h, ite_eq_right h]
  have h0 : basePDigit 7 (towerTau 7 6 * k) 0 = ((4 * k / 3 % 7 : ℕ) : ℤ) := by
    rw [basePDigit, tau_eq, show (4 / 3 : ℚ) * k / ((7 : ℕ) : ℚ) ^ (0 : ℤ) =
      ((4 * k : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by push_cast; simp; ring, Rat.floor_natCast_div_natCast]
    push_cast; rfl
  have h1 : basePDigit 7 (towerTau 7 6 * k) (-1) = ((28 * k / 3 % 7 : ℕ) : ℤ) := by
    rw [basePDigit, tau_eq, show (4 / 3 : ℚ) * k / ((7 : ℕ) : ℚ) ^ (-1 : ℤ) =
      ((28 * k : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by push_cast; rw [zpow_neg_one]; field_simp; ring,
      Rat.floor_natCast_div_natCast]
    push_cast; rfl
  have hiff := higherANumberDelta_eq_one_iff 7 6 (by norm_num) h
  rw [h0, h1, Nat.cast_lt] at hiff
  split_ifs with hlt
  · exact hiff.mp hlt
  · have h01 : higherANumberDelta 7 6 k = 0 ∨ higherANumberDelta 7 6 k = 1 := by
      unfold higherANumberDelta; split_ifs <;> simp
    exact h01.resolve_right fun h1 => hlt (hiff.mpr h1)

private lemma pow_odd (m : ℕ) : ∃ q : ℕ, 7 ^ (2 * m + 1) = 7 + 112 * q := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨3 + 49 * q, by rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, hq]; ring⟩

private lemma pow_even (m : ℕ) : ∃ q : ℕ, 7 ^ (2 * m + 2) = 49 + 112 * q := by
  obtain ⟨q, hq⟩ := pow_odd m
  exact ⟨7 * q, by rw [pow_succ, hq]; ring⟩

/- Floor and fractional part of `N + 112 q` times a fraction. -/
private lemma floor_fract (y t : ℚ) (a : ℕ) (h : y = a + t) (h0 : 0 ≤ t) (h1 : t < 1) :
    ⌊y⌋₊ = a ∧ Int.fract y = t := by
  have hf : ⌊y⌋₊ = a := by
    rw [Nat.floor_eq_iff (by rw [h]; positivity)]
    constructor <;> rw [h] <;> linarith
  refine ⟨hf, ?_⟩
  rw [Int.fract_eq_iff]
  exact ⟨h0, h1, a, by rw [h]; push_cast; ring⟩

private lemma cutoffs_odd (m : ℕ) : ∃ q : ℕ,
    (⌊(3 / 4 : ℚ) * 7 ^ (2 * m + 1)⌋₊ = 5 + 84 * q ∧
      Int.fract ((3 / 4 : ℚ) * 7 ^ (2 * m + 1)) = 1 / 4) ∧
      ⌊(3 / 16 : ℚ) * 7 ^ (2 * m + 1)⌋₊ = 1 + 21 * q ∧
        Int.fract ((3 / 16 : ℚ) * 7 ^ (2 * m + 1)) = 5 / 16 := by
  obtain ⟨q, hq⟩ := pow_odd m
  have hq' : (7 : ℚ) ^ (2 * m + 1) = 7 + 112 * q := by exact_mod_cast hq
  refine ⟨q, floor_fract _ _ _ ?_ (by norm_num) (by norm_num),
    floor_fract _ _ _ ?_ (by norm_num) (by norm_num)⟩ <;> rw [hq'] <;> push_cast <;> ring

private lemma cutoffs_even (m : ℕ) : ∃ q : ℕ,
    (⌊(3 / 4 : ℚ) * 7 ^ (2 * m + 2)⌋₊ = 36 + 84 * q ∧
      Int.fract ((3 / 4 : ℚ) * 7 ^ (2 * m + 2)) = 3 / 4) ∧
      ⌊(3 / 16 : ℚ) * 7 ^ (2 * m + 2)⌋₊ = 9 + 21 * q ∧
        Int.fract ((3 / 16 : ℚ) * 7 ^ (2 * m + 2)) = 3 / 16 := by
  obtain ⟨q, hq⟩ := pow_even m
  have hq' : (7 : ℚ) ^ (2 * m + 2) = 49 + 112 * q := by exact_mod_cast hq
  refine ⟨q, floor_fract _ _ _ ?_ (by norm_num) (by norm_num),
    floor_fract _ _ _ ?_ (by norm_num) (by norm_num)⟩ <;> rw [hq'] <;> push_cast <;> ring

private lemma cutoffs_zero :
    (⌊(3 / 4 : ℚ) * 7 ^ 0⌋₊ = 0 ∧ Int.fract ((3 / 4 : ℚ) * 7 ^ 0) = 3 / 4) ∧
      ⌊(3 / 16 : ℚ) * 7 ^ 0⌋₊ = 0 ∧ Int.fract ((3 / 16 : ℚ) * 7 ^ 0) = 3 / 16 :=
  ⟨floor_fract _ _ _ (by norm_num) (by norm_num) (by norm_num),
    floor_fract _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩

/- The part of the count that is summed over the levels `e ≤ n`. -/
private noncomputable def term (e : ℕ) : ℚ :=
  2 / 7 * Int.fract ((3 / 4 : ℚ) * 7 ^ e) - deltaZeroSumCorrection 7 6 (3 / 4) e -
    2 / 7 * Int.fract ((3 / 16 : ℚ) * 7 ^ e) + deltaZeroSumCorrection 7 6 (3 / 16) e

private lemma correction_eq (y : ℚ) (e a : ℕ) (h : ⌊y * 7 ^ e⌋₊ % 21 = a) :
    deltaZeroSumCorrection 7 6 y e =
      ∑ k ∈ Icc 1 a, (((if 7 ∣ k then 0 else if (4 * k / 3) % 7 < (28 * k / 3) % 7 then 1 else 0 :
        ℕ) : ℚ) - 2 / 7) := by
  rw [deltaZeroSumCorrection, tauDen_eq]
  push_cast
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [deltaZero_eq]
  norm_num

private lemma term_zero : term 0 = 9 / 56 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := cutoffs_zero
  rw [term, h2, h4, correction_eq _ _ 0 (by rw [h1]), correction_eq _ _ 0 (by rw [h3])]
  norm_num

private lemma term_odd (m : ℕ) : term (2 * m + 1) = 1 / 8 := by
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := cutoffs_odd m
  rw [term, h2, h4, correction_eq _ _ 5 (by rw [h1]; omega),
    correction_eq _ _ 1 (by rw [h3]; omega)]
  norm_num [sum_Icc_succ_top]

private lemma term_even (m : ℕ) : term (2 * m + 2) = 7 / 8 := by
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := cutoffs_even m
  rw [term, h2, h4, correction_eq _ _ 15 (by rw [h1]; omega),
    correction_eq _ _ 9 (by rw [h3]; omega)]
  norm_num [sum_Icc_succ_top]

private lemma sum_term (m : ℕ) : ∑ e ∈ range (2 * m + 1), term e = 9 / 56 + m := by
  induction m with
  | zero => simp [term_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      term_odd, term_even]
    push_cast; ring

private lemma count_eq (n : ℕ) : higherANumberLatticeCount 7 6 4 n =
    9 / 32 * 7 ^ (2 * n) + 3 / 112 +
      (floorSumCorrection 7 (4 / 3) n - floorSumCorrection 7 (16 / 3) n) +
        ∑ e ∈ range (n + 1), term e := by
  have hd : 6 ∣ 7 - 1 := by norm_num
  have h1 : 1 ≤ towerTau 7 6 := by rw [tau_eq]; norm_num
  have h2 : 1 ≤ towerGamma 7 6 4 := by rw [gamma_eq]; norm_num
  rw [(higherANumberLatticeCount_eq_sums 7 6 hd 4 n).2, sum_floor_difference 7 6 hd 4 n,
    sum_higherANumberDelta_eq 7 6 hd h1 n, sum_higherANumberDelta_eq 7 6 hd h2 n, tauDen_eq, tau_eq,
    gamma_eq]
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  norm_num
  ring

private lemma floorSum_tau (n a : ℕ) (t : ℚ) (h1 : ⌊(3 / 4 : ℚ) * 7 ^ n⌋₊ % 3 = a)
    (h2 : Int.fract ((3 / 4 : ℚ) * 7 ^ n) = t) :
    floorSumCorrection 7 (4 / 3) n = 1 / 2 * (-(2 / 3) + 4 / 3 * (1 - t)) * t +
      ∑ k ∈ Icc 1 a, (Int.fract ((4 / 3 : ℚ) * k) - 1 / 3) := by
  rw [floorSumCorrection, primeToPDen_of_not_dvd (by rw [den_tau]; norm_num), den_tau]
  have h : ((7 : ℕ) : ℚ) ^ n / (4 / 3) = 3 / 4 * 7 ^ n := by push_cast; ring
  rw [h, h1, h2]
  norm_num

private lemma floorSum_gamma (n a : ℕ) (t : ℚ) (h1 : ⌊(3 / 16 : ℚ) * 7 ^ n⌋₊ % 3 = a)
    (h2 : Int.fract ((3 / 16 : ℚ) * 7 ^ n) = t) :
    floorSumCorrection 7 (16 / 3) n = 1 / 2 * (-(2 / 3) + 16 / 3 * (1 - t)) * t +
      ∑ k ∈ Icc 1 a, (Int.fract ((16 / 3 : ℚ) * k) - 1 / 3) := by
  rw [floorSumCorrection, primeToPDen_of_not_dvd (by rw [den_gamma]; norm_num), den_gamma]
  have h : ((7 : ℕ) : ℚ) ^ n / (16 / 3) = 3 / 16 * 7 ^ n := by push_cast; ring
  rw [h, h1, h2]
  norm_num

/-- The count for `p = 7`, `d = 6` and `r = 4`. -/
theorem latticeCount_seven_six_four (n : ℕ) :
    higherANumberLatticeCount 7 6 4 n = 9 / 32 * 7 ^ (2 * n) + 1 / 2 * n - 9 / 32 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hcor : floorSumCorrection 7 (4 / 3) (2 * m) - floorSumCorrection 7 (16 / 3) (2 * m) =
        -(15 / 32) := by
      rcases m with _ | m
      · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := cutoffs_zero
        rw [mul_zero, floorSum_tau _ 0 _ (by rw [h1]) h2, floorSum_gamma _ 0 _ (by rw [h3]) h4]
        norm_num
      · obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := cutoffs_even m
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, floorSum_tau _ 0 _ (by rw [h1]; omega) h2,
          floorSum_gamma _ 0 _ (by rw [h3]; omega) h4]
        norm_num
    rw [count_eq, hcor, sum_term]
    push_cast; ring
  · obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := cutoffs_odd m
    have f1 : Int.fract ((4 / 3 : ℚ) * (1 : ℕ)) = 1 / 3 :=
      (floor_fract _ (1 / 3) 1 (by norm_num) (by norm_num) (by norm_num)).2
    have f2 : Int.fract ((4 / 3 : ℚ) * (2 : ℕ)) = 2 / 3 :=
      (floor_fract _ (2 / 3) 2 (by norm_num) (by norm_num) (by norm_num)).2
    have f3 : Int.fract ((16 / 3 : ℚ) * (1 : ℕ)) = 1 / 3 :=
      (floor_fract _ (1 / 3) 5 (by norm_num) (by norm_num) (by norm_num)).2
    have hcor : floorSumCorrection 7 (4 / 3) (2 * m + 1) -
        floorSumCorrection 7 (16 / 3) (2 * m + 1) = -(3 / 32) := by
      rw [floorSum_tau _ 2 _ (by rw [h1]; omega) h2, floorSum_gamma _ 1 _ (by rw [h3]; omega) h4,
        show Icc 1 2 = {1, 2} by decide, show Icc 1 1 = {1} by decide, sum_pair (by norm_num),
        sum_singleton, f1, f2, f3]
      norm_num
    rw [count_eq, hcor, sum_range_succ, sum_term, term_odd]
    push_cast; ring

/-- The base-`7` expansion of `γ⁻¹ = 3/16` has period `2`. -/
theorem period_gamma_inv : basePPeriod 7 (towerGamma 7 6 4)⁻¹ = 2 := by
  rw [basePPeriod, gamma_eq, show ((16 : ℚ) / 3)⁻¹ = 3 / 16 by norm_num,
    primeToPDen_of_not_dvd (by rw [den_gamma_inv]; norm_num), den_gamma_inv]
  exact orderOf_eq_prime (by decide) (by decide)

/-- The theorem applies with `L = 2`. -/
example : ∃ z : ℤ, (1 / 2 : ℚ) * (2 : ℕ) = z :=
  higherANumberLatticeCount_linear_coeff_mul_period 7 6 (by norm_num) 4 (1 / 2)
    (fun _ => -(9 / 32)) 0 2 (dvd_of_eq period_gamma_inv) (fun _ _ => rfl) fun n _ => by
      rw [latticeCount_seven_six_four, tau_eq, gamma_eq]
      norm_num
      ring

/-- Without the condition on the period of `γ⁻¹` the statement is false. -/
theorem not_without_period : ¬ ∀ (p d : ℕ) [Fact p.Prime], d ∣ p - 1 → ∀ (r : ℕ), 0 < r →
    ∀ (lam : ℚ) (ν : ℕ → ℚ) (N L : ℕ), 0 < L → (∀ n ≥ N, ν (n + L) = ν n) →
      (∀ n ≥ N, higherANumberLatticeCount p d r n =
        1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n) + lam * n + ν n) →
      ∃ z : ℤ, lam * L = z := by
  intro h
  obtain ⟨z, hz⟩ := h 7 6 (by norm_num) 4 (by norm_num) (1 / 2) (fun _ => -(9 / 32)) 0 1
    one_pos (fun _ _ => rfl) fun n _ => by
      rw [latticeCount_seven_six_four, tau_eq, gamma_eq]
      norm_num
      ring
  have h2 : (1 : ℤ) = 2 * z := by
    have : (1 : ℚ) = 2 * z := by rw [← hz]; norm_num
    exact_mod_cast this
  omega

end HigherANumbersPeriodicSumHigherANumberLatticeCountLinearCoeffMulPeriod
end MathlibExtTest.NumberTheory
