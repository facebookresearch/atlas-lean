/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A starting value outside the scalar Newton–Schulz interval

The real number `polarNewtonSchulzOutsideRoot`, a sum of two cube roots, is larger than `√3`
and satisfies the cubic equation `x³ − 3x − 4 = 0`.

## References

- [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
  (Appendix A, (36))][bernstein2024oldoptimizer].
-/

@[expose] public section

namespace Matrix

/-- The sum of the real cube roots of `2 + √3` and `2 − √3`.

Derived here as a solution of `x³ − 3x − 4 = 0`, which says that the scalar
Newton–Schulz update `(3x − x³)/2` equals `−2`.

Source: [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
(Appendix A, (36))][bernstein2024oldoptimizer]. -/
noncomputable def polarNewtonSchulzOutsideRoot : ℝ :=
  Real.rpow (2 + Real.sqrt 3) (1 / 3) + Real.rpow (2 - Real.sqrt 3) (1 / 3)

private theorem sqrt_three_data : 0 ≤ Real.sqrt (3 : ℝ) ∧ (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
  ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩

/-- The radical expression is larger than `√3` and satisfies the cubic
equation `x³ − 3x − 4 = 0`.

Derived here by multiplying the two cube roots, whose radicands multiply to one.

Source: [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
(Appendix A, (36))][bernstein2024oldoptimizer]. -/
theorem polarNewtonSchulzOutsideRoot_spec :
    Real.sqrt 3 < polarNewtonSchulzOutsideRoot ∧
      polarNewtonSchulzOutsideRoot ^ 3 - 3 * polarNewtonSchulzOutsideRoot - 4 = 0 := by
  obtain ⟨hs, hs2⟩ := sqrt_three_data
  have hlt : Real.sqrt 3 < (2 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  let a := (2 + Real.sqrt 3) ^ (1 / 3 : ℝ)
  let b := (2 - Real.sqrt 3) ^ (1 / 3 : ℝ)
  have ha₀ : 0 ≤ 2 + Real.sqrt 3 := by linarith
  have hb₀ : 0 ≤ 2 - Real.sqrt 3 := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have ha := hpow _ ha₀
  have hb := hpow _ hb₀
  have hab : a * b = 1 := by
    change _ ^ (1 / 3 : ℝ) * _ ^ (1 / 3 : ℝ) = 1
    rw [← Real.mul_rpow ha₀ hb₀, show (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 by nlinarith,
      Real.one_rpow]
  change Real.sqrt 3 < a + b ∧ (a + b) ^ 3 - 3 * (a + b) - 4 = 0
  have hx : (a + b) ^ 3 - 3 * (a + b) - 4 = 0 := by
    change a ^ (3 : ℕ) = 2 + Real.sqrt 3 at ha
    change b ^ (3 : ℕ) = 2 - Real.sqrt 3 at hb
    calc (a + b) ^ 3 - 3 * (a + b) - 4 =
        a ^ 3 + b ^ 3 + 3 * (a + b) * (a * b - 1) - 4 := by ring
      _ = 0 := by rw [ha, hb, hab]; ring
  refine ⟨?_, hx⟩
  by_contra! h
  have hx₀ : 0 ≤ a + b := add_nonneg (Real.rpow_nonneg ha₀ _) (Real.rpow_nonneg hb₀ _)
  have hsq : (a + b) ^ 2 ≤ 3 := hs2 ▸ pow_le_pow_left₀ hx₀ h 2
  nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hsq)]

end Matrix
