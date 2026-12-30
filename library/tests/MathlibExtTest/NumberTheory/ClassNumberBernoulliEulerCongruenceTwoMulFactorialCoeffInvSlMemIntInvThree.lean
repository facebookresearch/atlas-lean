/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceTwoMulFactorialCoeffInvSlMemIntInvThree

/-!
# Denominators of reciprocal Sl coefficients

For every `m`, the reciprocal coefficient theorem implies that the reduced denominator of the
coefficient of `u^(6m+3)` in `(Sl(u)/u)⁻¹` divides `2 * (6m+2)! * 3^k` for some `k`.
The example checks `m = 1`, where `2 * 8! = 80640`.

## Reference

Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 8
(`integers-2026-A112-lem-8`).
-/

namespace MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceTwoMulFactorialCoeffInvSlMemIntInvThree

open MetaMathlibExt PowerSeries

private theorem denominator_bound (S C : PowerSeries ℚ)
    (hS : derivative S = C ^ 2) (hC : derivative C = -(S ^ 2))
    (hS0 : constantCoeff S = 0) (hC0 : constantCoeff C = 1) (m : ℕ) :
    ∃ k : ℕ, (coeff (6 * m + 3) (PowerSeries.mk fun n => coeff (n + 1) S)⁻¹).den ∣
      2 * (6 * m + 2).factorial * 3 ^ k := by
  obtain ⟨a, k, ha⟩ := two_mul_factorial_coeff_inv_sl_mem_int_inv_three S C hS hC hS0 hC0 m
  refine ⟨k, ?_⟩
  have h : coeff (6 * m + 3) (PowerSeries.mk fun n => coeff (n + 1) S)⁻¹ =
      Rat.divInt a (2 * (6 * m + 2).factorial * 3 ^ k) := by
    rw [Rat.divInt_eq_div]
    push_cast
    apply (eq_div_iff (by positivity)).mpr
    have h := (eq_div_iff (by positivity)).mp ha
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  rw [h]
  exact_mod_cast Rat.den_dvd a (2 * (6 * m + 2).factorial * 3 ^ k)

example (S C T : PowerSeries ℚ)
    (hS : derivative S = C ^ 2) (hC : derivative C = -(S ^ 2))
    (hS0 : constantCoeff S = 0) (hC0 : constantCoeff C = 1) (hT : S = X * T) :
    ∃ k : ℕ, (coeff 9 T⁻¹).den ∣ 80640 * 3 ^ k := by
  have hshift : (PowerSeries.mk fun n => coeff (n + 1) S) = T := by
    ext n
    simp [hT]
  simpa [hshift, Nat.factorial] using denominator_bound S C hS hC hS0 hC0 1

end MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceTwoMulFactorialCoeffInvSlMemIntInvThree
