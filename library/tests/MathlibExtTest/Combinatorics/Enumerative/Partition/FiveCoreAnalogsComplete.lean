/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FiveCoreAnalogsComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open PowerSeries

namespace MetaMathlibExt.FiveCoreAnalogsCompleteTest

private noncomputable abbrev theta := rescale (-1 : ℤ) (ramanujanThetaPow 1 1)

-- Initial coefficients of `phiFiveCoreAnalog`: 1, 2, 4, 8, 14, 14.
private theorem phi_initial :
    phiFiveCoreAnalog 0 = 1 ∧ phiFiveCoreAnalog 1 = 2 ∧ phiFiveCoreAnalog 2 = 4 ∧
      phiFiveCoreAnalog 3 = 8 ∧ phiFiveCoreAnalog 4 = 14 ∧ phiFiveCoreAnalog 5 = 14 := by
  have ht : (ramanujanThetaPow 1 1).coeff 1 = 2 ∧ (ramanujanThetaPow 1 1).coeff 2 = 0 ∧
      (ramanujanThetaPow 1 1).coeff 3 = 0 ∧ (ramanujanThetaPow 1 1).coeff 4 = 2 ∧
      (ramanujanThetaPow 1 1).coeff 5 = 0 := by
    simp only [ramanujanThetaPow, coeff_mk]
    decide
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have hc0 : constantCoeff theta = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_ramanujanThetaPow]
    simp
  have h (n : ℕ) := congrArg (coeff n) mk_phiFiveCoreAnalog_mul
  change ∀ n, coeff n (mk phiFiveCoreAnalog * theta) =
    coeff n (expand 5 (by decide) theta ^ 5) at h
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk,
    ← map_pow, coeff_expand] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  norm_num [theta, Finset.sum_range_succ, coeff_rescale, t1, t2, t3, t4, t5,
    coeff_zero_eq_constantCoeff_apply, coeff_one_pow, constantCoeff_ramanujanThetaPow, hc0]
    at h0 h1 h2 h3 h4 h5
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

-- Initial coefficients of `psiFiveCoreAnalog`: 1, 1, 1, 2, 3, -1.
private theorem psi_initial :
    psiFiveCoreAnalog 0 = 1 ∧ psiFiveCoreAnalog 1 = 1 ∧ psiFiveCoreAnalog 2 = 1 ∧
      psiFiveCoreAnalog 3 = 2 ∧ psiFiveCoreAnalog 4 = 3 ∧ psiFiveCoreAnalog 5 = -1 := by
  have ht : (ramanujanThetaPow 1 3).coeff 1 = 1 ∧ (ramanujanThetaPow 1 3).coeff 2 = 0 ∧
      (ramanujanThetaPow 1 3).coeff 3 = 1 ∧ (ramanujanThetaPow 1 3).coeff 4 = 0 ∧
      (ramanujanThetaPow 1 3).coeff 5 = 0 := by
    simp only [ramanujanThetaPow, coeff_mk]
    decide
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have hc0 : constantCoeff (rescale (-1 : ℤ) (ramanujanThetaPow 1 3)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_ramanujanThetaPow]
    simp
  have h (n : ℕ) := congrArg (coeff n) mk_psiFiveCoreAnalog_mul
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk,
    ← map_pow, coeff_expand] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  norm_num [Finset.sum_range_succ, coeff_rescale, t1, t2, t3, t4, t5,
    coeff_zero_eq_constantCoeff_apply, coeff_one_pow, constantCoeff_ramanujanThetaPow, hc0]
    at h0 h1 h2 h3 h4 h5
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

-- 1. Positive test for `theta_level_five_identities`: verify coeff 1 of identity (5) is 1.
example : (ramanujanThetaPow 1 3 ^ 2 -
    X * expand 5 (by norm_num) (ramanujanThetaPow 1 3) ^ 2).coeff 1 =
      (ramanujanThetaPow 1 4 * ramanujanThetaPow 2 3).coeff 1 ∧
    (ramanujanThetaPow 1 4 * ramanujanThetaPow 2 3).coeff 1 = 1 := by
  have h5 := theta_level_five_identities.2.2.2.2.1
  have hc : (ramanujanThetaPow 1 4 * ramanujanThetaPow 2 3).coeff 1 = 1 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h14 : (ramanujanThetaPow 1 4).coeff 0 = 1 ∧ (ramanujanThetaPow 1 4).coeff 1 = 1 := by
      simp only [ramanujanThetaPow, coeff_mk]; decide
    have h23 : (ramanujanThetaPow 2 3).coeff 0 = 1 ∧ (ramanujanThetaPow 2 3).coeff 1 = 0 := by
      simp only [ramanujanThetaPow, coeff_mk]; decide
    simp [Finset.sum_range_succ, h14, h23]
  exact ⟨congrArg (coeff 1) h5, hc⟩

-- 2. Positive test for `fiveCoreCount_identities`: nonzero evaluations at `n = 1`.
example : fiveCoreCount 5 = 2 ∧ fiveCoreCount 9 = 5 := by
  have hc1 : fiveCoreCount 1 = 1 := by
    have h := (phiFiveCoreAnalog_eq_fiveCoreCount 0).1
    norm_num [phi_initial.2.2.1] at h
    omega
  have hc2 : fiveCoreCount 2 = 2 := by
    have h := (phiFiveCoreAnalog_eq_fiveCoreCount 0).2.1
    norm_num [phi_initial.2.2.2.1] at h
    omega
  obtain ⟨h5, h9⟩ := fiveCoreCount_identities 1
  norm_num [hc1, hc2] at h5 h9
  exact ⟨h5, h9⟩

-- 3. Positive test for `phiFiveCoreAnalog_eq_fiveCoreCount`: nonzero evaluations at `n = 0`.
example : phiFiveCoreAnalog 2 = 4 ∧ phiFiveCoreAnalog 3 = 8 ∧
    phiFiveCoreAnalog 6 = 20 ∧ phiFiveCoreAnalog 14 = 60 := by
  have hc2 : fiveCoreCount 2 = 2 := by
    have h := (phiFiveCoreAnalog_eq_fiveCoreCount 0).2.1
    norm_num [phi_initial.2.2.2.1] at h
    omega
  have hc6 : fiveCoreCount 6 = 6 := by
    have h := (psiFiveCoreAnalog_identities 0).2.2.2.2.2.1
    norm_num [psi_initial.2.2.2.2.1] at h
    omega
  have h0 := phiFiveCoreAnalog_eq_fiveCoreCount 0
  norm_num [hc2, hc6] at h0
  exact ⟨phi_initial.2.2.1, phi_initial.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2⟩

-- 4. Positive test for `phiFiveCoreAnalog_congruences`: nonzero check at `k = 2, n = 1`.
example : phiFiveCoreAnalog 26 ≡ 0 [ZMOD 10] ∧
    phiFiveCoreAnalog 34 ≡ 0 [ZMOD 10] ∧
    4 * phiFiveCoreAnalog 25 ≡ 5 * phiFiveCoreAnalog 1 - phiFiveCoreAnalog 5 [ZMOD 25] ∧
    phiFiveCoreAnalog 25 = 74 := by
  have hc := phiFiveCoreAnalog_congruences (k := 2) (by decide) 1
  have h25 : phiFiveCoreAnalog 25 = 74 := by
    have h := phiFiveCoreAnalog_five_pow_mul (k := 2) (by decide) 1
    norm_num [phi_initial.2.1, phi_initial.2.2.2.2.2] at h
    exact h
  exact ⟨hc.1, hc.2.1, hc.2.2, h25⟩

-- 5. Positive test for `psiFiveCoreAnalog_four_mul_add_three`: nonzero check at `n = 1`.
example : psiFiveCoreAnalog 7 = 2 := by
  have h := psiFiveCoreAnalog_four_mul_add_three 1
  norm_num [psi_initial.2.2.1] at h
  exact h

-- 6. Positive test for `psiFiveCoreAnalog_five_pow_mul`: nonzero check at `k = 2, n = 0`.
example : psiFiveCoreAnalog 72 = 6 * psiFiveCoreAnalog 12 - 5 := by
  have h := psiFiveCoreAnalog_five_pow_mul (k := 2) (by decide) 0
  norm_num [psi_initial.1] at h
  exact h

-- 7. Positive test for `psiFiveCoreAnalog_identities`: nonzero checks at `n = 1`.
example : psiFiveCoreAnalog 11 = 6 ∧ psiFiveCoreAnalog 16 = 0 ∧
    psiFiveCoreAnalog 25 = -6 := by
  have hc6 : fiveCoreCount 6 = 6 := by
    have h := (psiFiveCoreAnalog_identities 0).2.2.2.2.2.1
    norm_num [psi_initial.2.2.2.2.1] at h
    omega
  have h1 := psiFiveCoreAnalog_identities 1
  norm_num [hc6] at h1
  exact ⟨h1.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1⟩

-- 8. Positive test for `phiFiveCoreAnalog_eq_twenty_mul_psiFiveCoreAnalog` at `n = 0`.
example : phiFiveCoreAnalog 6 = 20 ∧ phiFiveCoreAnalog 14 = 60 := by
  have h0 := phiFiveCoreAnalog_eq_twenty_mul_psiFiveCoreAnalog 0
  norm_num [psi_initial.1, psi_initial.2.2.2.2.1] at h0
  exact h0

-- 9. Positive test for `psiFiveCoreAnalog_congruences`: nonzero check at `k = 2, n = 1`.
example : 4 * psiFiveCoreAnalog 97 ≡ 5 * psiFiveCoreAnalog 1 - psiFiveCoreAnalog 17 [ZMOD 25] ∧
    psiFiveCoreAnalog 947 ≡ 0 [ZMOD 6] ∧
    psiFiveCoreAnalog 1047 ≡ 0 [ZMOD 6] := by
  have h := psiFiveCoreAnalog_congruences (k := 2) (by decide) 1
  norm_num at h
  exact h

-- 10. Positive test for `psiFiveCoreAnalog_sign_densities`: all three density bounds are positive.
example : 0 < {n : ℕ | 0 < n ∧ psiFiveCoreAnalog n = 0}.lowerDensity ∧
    1 / 2 < {n : ℕ | 0 < n ∧ 0 < psiFiveCoreAnalog n}.lowerDensity ∧
    0 < {n : ℕ | 0 < n ∧ psiFiveCoreAnalog n < 0}.lowerDensity := by
  obtain ⟨h0, hp, hn⟩ := psiFiveCoreAnalog_sign_densities
  exact ⟨by linarith, by linarith, by linarith⟩

-- Genuine negative boundary test 1: the `if n = 0` guard in `psiFiveCoreAnalog_identities`
-- (`b̄₅(4n+1) = c₅(n) - 2 b̄₅(2n-1)`) is necessary; dropping the guard at `n = 0` fails (`1 ≠ -1`).
example : psiFiveCoreAnalog (4 * 0 + 1) ≠
    fiveCoreCount 0 - 2 * psiFiveCoreAnalog (2 * 0 - 1) := by
  have hc0 : fiveCoreCount 0 = 1 := by
    have h := (phiFiveCoreAnalog_eq_fiveCoreCount 0).2.2.1
    norm_num [phi_initial.2.1] at h
    omega
  norm_num [hc0, psi_initial.1, psi_initial.2.1]

-- Genuine negative boundary test 2: the modulus `5^k` in `phiFiveCoreAnalog_congruences` is sharp
-- at `k = 2, n = 1` (`296 ≢ -4 [ZMOD 125]`), and shifting `20*n + 6` to `20*n + 5` fails mod 10.
example : ¬ (4 * phiFiveCoreAnalog (5 ^ 2 * 1) ≡
      5 * phiFiveCoreAnalog 1 - phiFiveCoreAnalog (5 * 1) [ZMOD 5 ^ 3]) ∧
    ¬ (phiFiveCoreAnalog (20 * 0 + 5) ≡ 0 [ZMOD 10]) := by
  have h25 : phiFiveCoreAnalog 25 = 74 := by
    have h := phiFiveCoreAnalog_five_pow_mul (k := 2) (by decide) 1
    norm_num [phi_initial.2.1, phi_initial.2.2.2.2.2] at h
    exact h
  have h1 := phi_initial.2.1
  have h5 := phi_initial.2.2.2.2.2
  constructor
  · intro hc
    rw [show 5 ^ 2 * 1 = 25 by norm_num, h25, h1, show 5 * 1 = 5 by norm_num, h5] at hc
    rw [Int.ModEq] at hc
    norm_num at hc
  · intro hc
    rw [show 20 * 0 + 5 = 5 by norm_num, h5, Int.ModEq] at hc
    norm_num at hc

end MetaMathlibExt.FiveCoreAnalogsCompleteTest
