/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaSigmaOddGeneratingFunction

/-!
# Tests for the generating function of the odd-indexed coefficients of `σ`

The identity is solved for the generating function, its coefficients of `q` and `q^2` give
`P_σ(3) = 2` and `P_σ(5) = 3`, and the even-indexed coefficients do not satisfy it.
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaSigmaOddGeneratingFunction

local notation "𝔣" => qEulerProduct

/-- The generating function as a quotient of Euler products. -/
example : PowerSeries.mk (fun n => coeff (2 * n + 1) mockThetaSigma) =
    𝔣 2 ^ 2 * 𝔣 6 ^ 2 * invOfUnit (𝔣 1 ^ 2 * 𝔣 3) 1 := by
  have h : 𝔣 1 ^ 2 * 𝔣 3 * invOfUnit (𝔣 1 ^ 2 * 𝔣 3) 1 = 1 :=
    mul_invOfUnit _ 1 (by simp [constantCoeff_qEulerProduct])
  linear_combination
    invOfUnit (𝔣 1 ^ 2 * 𝔣 3) 1 * mockThetaSigma_odd_generatingFunction -
      PowerSeries.mk (fun n => coeff (2 * n + 1) mockThetaSigma) * h

/-- The coefficients of `q` and `q^2` in the identity give `P_σ(3) = 2` and `P_σ(5) = 3`. -/
example : coeff 3 mockThetaSigma = 2 ∧ coeff 5 mockThetaSigma = 3 := by
  have h₀ := coeff_mockThetaSigma_zero_one.2
  have h₁ := congrArg (coeff 1) mockThetaSigma_odd_generatingFunction
  have h₂ := congrArg (coeff 2) mockThetaSigma_odd_generatingFunction
  have hc (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
      coeff n (𝔣 k) = if k ∣ n then coeff (n / k) (pentagonalSeries ℤ) else 0 := by
    rw [qEulerProduct_eq_expand k hk, coeff_expand]
  have p₀ : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, constantCoeff_qEulerProduct le_rfl]
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, pow_two, hc, p₀, coeff_pentagonalSeries_one,
    coeff_pentagonalSeries_two, h₀] at h₁ h₂
  omega

/-- The even-indexed coefficients do not satisfy the identity, since `P_σ(0) = 0`. -/
example : 𝔣 1 ^ 2 * 𝔣 3 * PowerSeries.mk (fun n => coeff (2 * n) mockThetaSigma) ≠
    𝔣 2 ^ 2 * 𝔣 6 ^ 2 := by
  intro h
  simpa [constantCoeff_qEulerProduct, coeff_mockThetaSigma_zero_one.1] using
    congrArg constantCoeff h

end MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaSigmaOddGeneratingFunction
