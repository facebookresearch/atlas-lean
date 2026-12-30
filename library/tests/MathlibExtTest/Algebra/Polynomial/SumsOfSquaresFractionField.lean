/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.SumsOfSquaresFractionField
import Mathlib.FieldTheory.RatFunc.Basic

namespace MathlibExt.Algebra.Polynomial.SumsOfSquares.Tests

open _root_.Polynomial

-- Over `ℚ`, with `RatFunc ℚ` as the fraction field: a polynomial that is a sum of two squares of
-- rational functions is a sum of two squares of polynomials.
example (f : ℚ[X]) (g : Fin 2 → RatFunc ℚ) (h : ∑ i, g i ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) f) :
    ∃ p : Fin 2 → ℚ[X], ∑ i, p i ^ 2 = f :=
  (exists_sum_sq_eq_algebraMap_iff (by rw [ringChar.eq_zero]; decide) 2 (by norm_num) f).mp
    ⟨g, h⟩

-- Over `ℚ`, with `FractionRing ℚ[X]` as the fraction field: `X ^ 2 + 1`, a sum of two squares of
-- polynomials, is a sum of two squares in the fraction field.
example : ∃ g : Fin 2 → FractionRing ℚ[X],
    ∑ i, g i ^ 2 = algebraMap ℚ[X] (FractionRing ℚ[X]) (X ^ 2 + 1) :=
  (exists_sum_sq_eq_algebraMap_iff (by rw [ringChar.eq_zero]; decide) 2 (by norm_num)
    (X ^ 2 + 1)).mpr ⟨![X, 1], by simp [Fin.sum_univ_two]⟩

-- Over `ℚ`, with `RatFunc ℚ` as the fraction field, for `m = 1`: a polynomial that is the square
-- of a rational function is the square of a polynomial.
example (f : ℚ[X]) (g : RatFunc ℚ) (h : g ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) f) :
    ∃ p : ℚ[X], p ^ 2 = f := by
  obtain ⟨p, hp⟩ := (exists_sum_sq_eq_algebraMap_iff (by rw [ringChar.eq_zero]; decide) 1 le_rfl
    f).mp ⟨fun _ => g, by simpa using h⟩
  exact ⟨p 0, by simpa using hp⟩

end MathlibExt.Algebra.Polynomial.SumsOfSquares.Tests
