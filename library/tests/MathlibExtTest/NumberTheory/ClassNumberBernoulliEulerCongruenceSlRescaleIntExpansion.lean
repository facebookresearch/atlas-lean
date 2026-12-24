/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceSlRescaleIntExpansion

/-!
# Tests for integer rescaling of the Eisenstein sine
-/

open PowerSeries

section

variable (S T : PowerSeries ℚ)
  (hS : derivative S = T ^ 2) (hT : derivative T = -(S ^ 2))
  (hS0 : constantCoeff S = 0) (hT0 : constantCoeff T = 1)

-- Extracting the fourth coefficient determines the leading term of each correction.
example : ∃ g h : PowerSeries ℚ,
    (∀ n, ∃ (a : ℤ) (k : ℕ), coeff n g = a / 3 ^ k) ∧
    (∀ n, ∃ (a : ℤ) (j k : ℕ), coeff n h = a / ((-2 : ℚ) ^ j * 3 ^ k)) ∧
    rescale (-2 : ℚ) S = (-2 : ℚ) • S + S ^ 4 * g.subst (S ^ 3) ∧
    (-2 : ℚ) • S = rescale (-2 : ℚ) S +
      (-2 : ℚ) • (S ^ 3 * rescale (-2 : ℚ) S * h.subst (S ^ 3)) ∧
    constantCoeff g = -3 ∧ constantCoeff h = 3 / 4 := by
  obtain ⟨⟨g, hg, hge⟩, hex⟩ :=
    MetaMathlibExt.sl_rescale_int_expansion S T hS hT hS0 hT0 (-2)
  obtain ⟨h, hh, hhe⟩ := hex (by norm_num)
  norm_num only [Int.cast_neg, Int.cast_ofNat] at hh hge hhe
  obtain ⟨P, hP⟩ := X_dvd_iff.mpr hS0
  have hP0 : constantCoeff P = 1 := by
    have he := congrArg (coeff 0) hS
    rw [coeff_derivative, hP] at he
    simpa [hT0] using he
  have hDT : derivative T = -(X ^ 2 * P ^ 2) := by rw [hT, hP, mul_pow]
  have ht1 : coeff 1 T = 0 := by
    have he := congrArg (coeff 0) hDT
    simpa [coeff_derivative] using he
  have ht2 : coeff 2 T = 0 := by
    have he := congrArg (coeff 1) hDT
    norm_num [coeff_derivative, coeff_X_pow_mul'] at he
    linarith only [he]
  have ht3 : coeff 3 T = -(1 / 3) := by
    have he := congrArg (coeff 2) hDT
    norm_num [coeff_derivative, coeff_X_pow_mul', hP0] at he
    linarith only [he]
  have hs4 : coeff 4 S = -(1 / 6) := by
    have he := congrArg (coeff 3) hS
    rw [coeff_derivative, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
    norm_num [Finset.sum_range_succ, hT0, ht1, ht2, ht3] at he
    linarith only [he]
  have hZ : constantCoeff (S ^ 3) = 0 := by simp [hS0]
  have hconst (A : PowerSeries ℚ) : constantCoeff (A.subst (S ^ 3)) = constantCoeff A :=
    constantCoeff_subst_of_constantCoeff_zero hZ A
  have hgf : S ^ 4 * g.subst (S ^ 3) = X ^ 4 * (P ^ 4 * g.subst (S ^ 3)) := by
    rw [hP, mul_pow, mul_assoc]
  have hg0 : constantCoeff g = -3 := by
    have he := congrArg (coeff 4) hge
    rw [hgf] at he
    norm_num [coeff_rescale, hs4, coeff_X_pow_mul', hP0, hconst, smul_eq_mul] at he
    linarith only [he]
  let Q := (-2 : ℚ) • rescale (-2 : ℚ) P
  have hQ0 : constantCoeff Q = -2 := by
    have he : constantCoeff (rescale (-2 : ℚ) P) = constantCoeff P := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    simp [Q, he, hP0]
  have hQ : rescale (-2 : ℚ) S = X * Q := by
    dsimp only [Q]
    rw [hP, map_mul, rescale_X, smul_eq_C_mul]
    ring
  have hhf : S ^ 3 * rescale (-2 : ℚ) S * h.subst (S ^ 3) =
      X ^ 4 * (P ^ 3 * Q * h.subst (S ^ 3)) := by
    rw [hQ, hP]
    ring
  have hh0 : constantCoeff h = 3 / 4 := by
    have he := congrArg (coeff 4) hhe
    rw [hhf] at he
    norm_num [coeff_rescale, hs4, coeff_X_pow_mul', hP0, hQ0, hconst, smul_eq_mul] at he
    linarith only [he]
  exact ⟨g, h, hg, hh, hge, hhe, hg0, hh0⟩

end
