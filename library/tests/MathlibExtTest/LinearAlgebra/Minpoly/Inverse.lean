/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Basic.Real.Basic
import MathlibExt.LinearAlgebra.Minpoly.Inverse
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Minpoly.Inverse

-- Reversal exchanges the leading and constant coefficients; making it monic inverts p(0).
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (u : (End K V)ˣ) :
    (minpoly K (↑u⁻¹ : End K V)).coeff 0 = ((minpoly K (u : End K V)).coeff 0)⁻¹ := by
  rw [End.minpoly_inv_unit, coeff_mul_C, coeff_zero_reverse,
    (minpoly.monic (LinearMap.isIntegral _)).leadingCoeff, one_mul]

-- In the textbook quintic the reciprocal must be normalized by four, not just reversed.
example {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (u : (End ℝ V)ˣ)
    (h : minpoly ℝ (u : End ℝ V) = C 4 + C 5 * X ^ 1 + C (-6) * X ^ 2 + C (-7) * X ^ 3 +
      C 2 * X ^ 4 + X ^ 5) :
    minpoly ℝ (↑u⁻¹ : End ℝ V) = (X ^ 5 * C 4 + X ^ 4 * C 5 - X ^ 3 * C 6 - X ^ 2 * C 7 +
      X * C 2 + 1) * C (4 : ℝ)⁻¹ := by
  rw [End.minpoly_inv_unit, h]
  let p : ℝ[X] := C 4 + C 5 * X ^ 1 + C (-6) * X ^ 2 + C (-7) * X ^ 3 + C 2 * X ^ 4 + X ^ 5
  have hd : p.natDegree = 5 := by dsimp [p]; compute_degree <;> norm_num
  have hc : p.coeff 0 = 4 := by simp [p, coeff_zero_eq_eval_zero]
  change reflect p.natDegree p * C (p.coeff 0)⁻¹ = _
  rw [hd, hc]
  congr 1
  simp only [p, reflect_add, reflect_C_mul_X_pow, reflect_C, reflect_monomial,
    revAt_le (by decide : 1 ≤ 5), revAt_le (by decide : 2 ≤ 5), revAt_le (by decide : 3 ≤ 5),
    revAt_le (by decide : 4 ≤ 5), revAt_le (by decide : 5 ≤ 5)]
  simp only [map_neg]
  ring

end MathlibExtTest.LinearAlgebra.Minpoly.Inverse
