/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EllipticCurveTwoPQRankFinrankPointTwoMulMulEqOneOrThree
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

namespace MathlibExtTest.EllipticCurveTwoPQRankFinrankPointTwoMulMulEqOneOrThree

private abbrev curve (p q : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -(2 * p * q : ℚ), 0⟩

-- Both primes are congruent to 1 modulo 8, and 17 is a nonresidue modulo 41.
example (hparity : Odd (Module.finrank ℤ (curve 17 41).toProjective.Point)) :
    Module.finrank ℤ (curve 17 41).toProjective.Point = 1 ∨
      Module.finrank ℤ (curve 17 41).toProjective.Point = 3 :=
  MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three (p := 17) (q := 41)
    (hp := by norm_num) (hq := by norm_num) (hpq := by decide)
    (E := curve 17 41) (hE := rfl) (hcase := Or.inl ⟨rfl, rfl, by norm_num⟩) hparity

-- Both primes are congruent to 7 modulo 8.
example (hparity : Odd (Module.finrank ℤ (curve 7 23).toProjective.Point)) :
    Module.finrank ℤ (curve 7 23).toProjective.Point = 1 ∨
      Module.finrank ℤ (curve 7 23).toProjective.Point = 3 :=
  MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three (p := 7) (q := 23)
    (hp := by norm_num) (hq := by norm_num) (hpq := by decide)
    (E := curve 7 23) (hE := rfl) (hcase := Or.inr (Or.inl ⟨rfl, rfl⟩)) hparity

-- The prime 17 is congruent to 1 modulo 8 and is a residue modulo 13, which is 5 modulo 8.
example (hparity : Odd (Module.finrank ℤ (curve 17 13).toProjective.Point)) :
    Module.finrank ℤ (curve 17 13).toProjective.Point = 1 ∨
      Module.finrank ℤ (curve 17 13).toProjective.Point = 3 :=
  MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three (p := 17) (q := 13)
    (hp := by norm_num) (hq := by norm_num) (hpq := by decide)
    (E := curve 17 13) (hE := rfl) (hcase := Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩))
    hparity

-- An odd rank in the residue branch with `q ≡ 7 (mod 8)` is never five.
example (hparity : Odd (Module.finrank ℤ (curve 17 47).toProjective.Point)) :
    Module.finrank ℤ (curve 17 47).toProjective.Point ≠ 5 := by
  have h := MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three (p := 17) (q := 47)
    (hp := by norm_num) (hq := by norm_num) (hpq := by decide)
    (E := curve 17 47) (hE := rfl) (hcase := Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩))
    hparity
  omega

end MathlibExtTest.EllipticCurveTwoPQRankFinrankPointTwoMulMulEqOneOrThree
