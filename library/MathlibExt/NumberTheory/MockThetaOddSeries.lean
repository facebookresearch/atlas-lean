/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MockThetaCoefficients
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree

/-!
# Odd coefficients of the eighth-order mock theta function

Subtracting the sign-rescaled series kills every even coefficient and doubles every odd
coefficient. After removing this factor and the initial power of the variable, substitution
of the square of the variable is injective.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

private lemma sign_difference (F : ℤ⟦X⟧) :
    F - rescale (-1 : ℤ) F = 2 * (X * expand 2 two_ne_zero (mk fun n ↦ coeff (2 * n + 1) F)) := by
  ext i
  cases i with
  | zero => simp only [map_sub, coeff_rescale, pow_zero, one_mul, sub_self, coeff_ofNat_mul,
      coeff_zero_X_mul, mul_zero]
  | succ n =>
    rw [map_sub, coeff_rescale, coeff_ofNat_mul, coeff_succ_X_mul]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show n = 2 * k by omega, coeff_expand_mul, coeff_mk, pow_succ, pow_mul]
      simp only [even_two, Even.neg_pow, one_pow, one_mul]
      ring
    · have he : Even (n + 1) := ⟨k + 1, by omega⟩
      rw [he.neg_one_pow, one_mul, sub_self, coeff_expand_of_not_dvd]
      · simp
      · omega

/-- **Generating function for the odd-indexed coefficients of $v(q)$.** Let $P_v(n)$ be the
coefficient of $q^n$ in the eighth-order mock theta function $v(q)$, and for $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Then, as integer power series,
$f_1 f_2 \sum_{n \ge 0} P_v(2n+1) q^n = f_4^3$, that is,
$\sum_{n \ge 0} P_v(2n+1) q^n = f_4^3 / (f_1 f_2)$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 1 (`integers-2025-A72-thm-1`). -/
public theorem mockThetaV_odd_generatingFunction :
    𝔣 1 * 𝔣 2 * PowerSeries.mk (fun n => coeff (2 * n + 1) mockThetaV) = 𝔣 4 ^ 3 := by
  let A : ℤ⟦X⟧ := mk fun n ↦ coeff (2 * n + 1) mockThetaV
  have h := qEulerProduct_mul_mockThetaV_sub_rescale
  rw [sign_difference] at h
  have hexp : expand 2 two_ne_zero (𝔣 1 * 𝔣 2 * A) = expand 2 two_ne_zero (𝔣 4 ^ 3) := by
    simp only [map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 4 two_ne_zero (by decide), Nat.reduceMul]
    have htwo : (2 : ℤ⟦X⟧) ≠ 0 := fun h ↦ by
      have h₀ := congrArg (constantCoeff (R := ℤ)) h
      norm_num only [map_ofNat, map_zero] at h₀
    apply mul_left_cancel₀ (mul_ne_zero htwo X_ne_zero)
    convert h using 1
    unfold A
    ring
  ext n
  simpa only [coeff_expand_mul] using congrArg (coeff (2 * n)) hexp

end MetaMathlibExt
