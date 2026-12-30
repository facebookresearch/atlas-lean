/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPowerSeries.Rational
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Tests for rational multivariate formal power series

Polynomials, the zero series and inverses of polynomials with nonzero constant coefficient are
rational. The series $\sum_{k \ge 0} x^{2^k}$ is not.
-/

open MvPowerSeries

namespace MathlibExtTest.RingTheory.MvPowerSeries.Rational

variable {d : ℕ}

-- A polynomial is rational, with denominator 1.
example (P : MvPolynomial (Fin d) ℂ) : IsRational (P : MvPowerSeries (Fin d) ℂ) :=
  ⟨P, 1, by simp, by simp⟩

-- The numerator may be zero: the zero series is rational.
example : IsRational (0 : MvPowerSeries (Fin d) ℂ) :=
  ⟨0, 1, by simp, by simp⟩

-- The inverse of a polynomial that does not vanish at the origin is rational.
example (B : MvPolynomial (Fin d) ℂ) (hB : MvPolynomial.constantCoeff B ≠ 0) :
    IsRational (B : MvPowerSeries (Fin d) ℂ)⁻¹ :=
  ⟨1, B, hB, by
    rw [MvPolynomial.coe_one]
    refine MvPowerSeries.mul_inv_cancel _ ?_
    rwa [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]⟩

-- The series in one variable `x` that is the sum of `x ^ (2 ^ k)` over all `k`.
open scoped Classical in
private noncomputable def lacunary : MvPowerSeries (Fin 1) ℂ :=
  fun e => if ∃ k : ℕ, e 0 = 2 ^ k then 1 else 0

open scoped Classical in
private theorem coeff_lacunary (e : Fin 1 →₀ ℕ) :
    coeff e lacunary = if ∃ k : ℕ, e 0 = 2 ^ k then 1 else 0 :=
  rfl

-- That series is not rational: its gaps outgrow the degrees of any two polynomials.
example : ¬ IsRational lacunary := by
  classical
  rintro ⟨A, B, hB, h⟩
  let N := A.totalDegree + B.totalDegree
  let e : Fin 1 →₀ ℕ := Finsupp.single 0 (2 ^ (N + 1))
  have he : e 0 = 2 ^ (N + 1) := Finsupp.single_eq_same
  have hN : N < 2 ^ N := Nat.lt_two_pow_self
  -- A polynomial has no coefficient beyond its total degree.
  have hP (P : MvPolynomial (Fin 1) ℂ) (u : Fin 1 →₀ ℕ) (hu : P.totalDegree < u 0) :
      P.coeff u = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt <| hu.trans_le <| by
      by_cases h0 : u 0 = 0
      · simp [h0]
      · exact Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.2 h0)
  -- At degree `2 ^ (N + 1)` only the constant coefficient of `B` contributes to the product.
  have hc := congrArg (coeff e) h
  rw [coeff_mul, MvPolynomial.coeff_coe, hP A e (by rw [he, pow_succ]; omega),
    Finset.sum_eq_single (0, e)] at hc
  · rw [coeff_lacunary, ite_eq_left ⟨N + 1, he⟩, mul_one, MvPolynomial.coeff_coe] at hc
    exact hB hc
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have huv0 : u 0 + v 0 = 2 ^ (N + 1) := by rw [← he, ← huv]; rfl
    by_cases hv : ∃ k : ℕ, v 0 = 2 ^ k
    · obtain ⟨k, hk⟩ := hv
      have hu : u 0 ≠ 0 := fun h0 => hne <| by
        obtain rfl : u = 0 := by ext; exact h0
        simpa using huv
      have hkN : k < N + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
      have : 2 ^ k ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [MvPolynomial.coeff_coe, hP B u (by rw [pow_succ] at huv0; omega), zero_mul]
    · rw [coeff_lacunary, ite_eq_right hv, mul_zero]
  · intro h0
    simp at h0

end MathlibExtTest.RingTheory.MvPowerSeries.Rational
