/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EllipticCurveTwoPQRankFinrankPointTwoMulMulEqThree
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

namespace MathlibExtTest.EllipticCurveTwoPQRankFinrankPointTwoMulMulEqThree

/-- The curve `y² = x³ - 2pqx` with `p = 272r² + 120r + 9` and `q = 544r² + 240r + 27`. -/
private abbrev curve (r : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -(2 * (272 * r ^ 2 + 120 * r + 9 : ℕ) * (544 * r ^ 2 + 240 * r + 27 : ℕ) : ℚ), 0⟩

-- `r = 1`: the primes `p = 401` and `q = 811`, so `E : y² = x³ - 650422x`.
example (hparity : Odd (Module.finrank ℤ (⟨0, 0, 0, -650422, 0⟩ :
    WeierstrassCurve ℚ).toProjective.Point)) :
    Module.finrank ℤ (⟨0, 0, 0, -650422, 0⟩ : WeierstrassCurve ℚ).toProjective.Point = 3 :=
  MetaMathlibExt.finrank_point_two_mul_mul_eq_three (r := 1) (by norm_num) (by norm_num)
    (by norm_num) _ (by norm_num) hparity

-- `r = 10`: the primes `p = 28409` and `q = 56827`.
example (hparity : Odd (Module.finrank ℤ (curve 10).toProjective.Point)) :
    Module.finrank ℤ (curve 10).toProjective.Point = 3 :=
  MetaMathlibExt.finrank_point_two_mul_mul_eq_three (r := 10) (by norm_num) (by norm_num)
    (by norm_num) _ rfl hparity

-- Under the parity hypothesis the rank is not one, unlike the cases of Theorem 1 (i).
example (hparity : Odd (Module.finrank ℤ (curve 17).toProjective.Point)) :
    Module.finrank ℤ (curve 17).toProjective.Point ≠ 1 := by
  rw [MetaMathlibExt.finrank_point_two_mul_mul_eq_three (r := 17) (by norm_num) (by norm_num)
    (by norm_num) _ rfl hparity]
  decide

-- Both primes are one modulo eight, and 17 is a quadratic residue modulo 89.
private abbrev residueCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -3026, 0⟩

example (hparity : Odd (Module.finrank ℤ residueCurve.toProjective.Point)) :
    Module.finrank ℤ residueCurve.toProjective.Point = 1 ∨
      Module.finrank ℤ residueCurve.toProjective.Point = 3 ∨
      Module.finrank ℤ residueCurve.toProjective.Point = 5 :=
  MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three_or_five (p := 17) (q := 89)
    (by norm_num) (by norm_num) (by decide) residueCurve (by norm_num [residueCurve])
    ⟨rfl, rfl, by norm_num⟩ hparity

end MathlibExtTest.EllipticCurveTwoPQRankFinrankPointTwoMulMulEqThree
