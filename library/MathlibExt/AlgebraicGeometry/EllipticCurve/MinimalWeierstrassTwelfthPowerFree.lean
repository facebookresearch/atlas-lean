/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Weierstrass equations over `ℚ` whose discriminant has no prime twelfth-power factor

An integral Weierstrass equation over `ℚ` whose discriminant is divisible by no twelfth power of
a prime has the least absolute value of the discriminant among the integral equations obtained
from it by a change of variables over `ℚ`
(`WeierstrassCurve.abs_Δ_le_of_forall_prime_pow_twelve_not_dvd`).
-/

@[expose] public section

namespace WeierstrassCurve

/-- **An integral Weierstrass equation over `ℚ` whose discriminant has no prime twelfth-power
factor has the least `|Δ|` among its integral variable changes.** Let `W` and `W'` be Weierstrass
curves over `ℤ`, and suppose that no `p ^ 12`, for `p` a prime of `ℤ`, divides the discriminant
`Δ_W` (so `Δ_W ≠ 0`). If the base change of `W'` to `ℚ` is `C • W` for a change of variables `C`
over `ℚ` (here `W` stands for its base change to `ℚ`), then `|Δ_W| ≤ |Δ_{W'}|`. Derived here
from the transformation law `Δ(C • W) = u⁻¹² Δ_W`: writing `u⁻¹ = n / d` in lowest terms,
`d ^ 12` divides `Δ_W`, so `d = 1` and `Δ_{W'} = n ^ 12 Δ_W` with `n ≠ 0`. -/
theorem abs_Δ_le_of_forall_prime_pow_twelve_not_dvd {W W' : WeierstrassCurve ℤ}
    (h : ∀ p : ℤ, Prime p → ¬ p ^ 12 ∣ W.Δ) (C : VariableChange ℚ)
    (hC : W'.baseChange ℚ = C • W.baseChange ℚ) : |W.Δ| ≤ |W'.Δ| := by
  have key : (W'.Δ : ℚ) = ((C.u : ℚ)⁻¹) ^ 12 * W.Δ := by
    have := congrArg WeierstrassCurve.Δ hC
    rw [variableChange_Δ] at this
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, inv_pow] using this
  set q : ℚ := (C.u : ℚ)⁻¹
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr (inv_ne_zero (Units.ne_zero _))
  have heq : W'.Δ * (q.den : ℤ) ^ 12 = q.num ^ 12 * W.Δ := by
    have h1 : q * q.den = q.num := Rat.mul_den_eq_num q
    have : (W'.Δ : ℚ) * (q.den : ℚ) ^ 12 = (q.num : ℚ) ^ 12 * W.Δ := by
      rw [key, ← h1]; ring
    exact_mod_cast this
  have hcop : IsCoprime ((q.den : ℤ) ^ 12) (q.num ^ 12) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)).symm.pow
  have hdvd : (q.den : ℤ) ^ 12 ∣ W.Δ :=
    hcop.dvd_of_dvd_mul_left ⟨W'.Δ, by rw [← heq, mul_comm]⟩
  have hden : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact h p (Nat.prime_iff_prime_int.mp hp)
      ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpd) 12).trans hdvd)
  rw [hden, Nat.cast_one, one_pow, mul_one] at heq
  calc |W.Δ| = 1 * |W.Δ| := (one_mul _).symm
    _ ≤ |q.num| ^ 12 * |W.Δ| := by
        gcongr
        exact one_le_pow₀ (Int.one_le_abs hnum)
    _ = |W'.Δ| := by rw [heq, abs_mul, abs_pow]

end WeierstrassCurve
