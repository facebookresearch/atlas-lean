/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CentralBinomialReciprocalMultisectionComplete
import Mathlib.Tactic.NormNum

/-! # Tests for `CentralBinomialReciprocalMultisectionComplete` -/

namespace MathlibExtTest.Combinatorics.Enumerative.CentralBinomialReciprocalMultisectionComplete

open MetaMathlibExt Polynomial

/-- Positive test for `hasDerivAt_arcsinAntiderivP_pow_mul_centralBinomReciprocalH` at `l = 1`,
`x = 1`, using the explicit polynomial `P₁ = -6 X` (solving `2(4 - X) P₁' = 8 X - Q₁` with
`Q₁ = 48 - 4 X` and `P₁(0) = 0`). -/
example :
    HasDerivAt (fun y : ℝ => aeval y (-6 * X : ℚ[X]) +
        (arcsinAntiderivC 1 : ℝ) * Real.arcsin (√y / 2) ^ 2 +
        Real.arcsin (√y / 2) * √y / √(4 - y) * aeval y (arcsinAntiderivQ 1))
      ((1 : ℝ) ^ 1 * centralBinomReciprocalH 1) 1 := by
  refine (hasDerivAt_arcsinAntiderivP_pow_mul_centralBinomReciprocalH (l := 1) le_rfl).2
    (-6 * X) (by simp) ?_ 1 (by norm_num) (by norm_num)
  simp only [arcsinAntiderivQ, arcsinAntiderivQCoeff, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [derivative_neg, derivative_mul, derivative_X, map_ofNat]
  ring

/-- Positive test for `hasDerivAt_arcsinAntiderivP_pow_mul_centralBinomReciprocalH` existence
at `l = 2`. -/
example :
    ∃ P : ℚ[X], P.eval 0 = 0 ∧
      2 * (C 4 - X) * derivative P = 8 * X ^ 2 - arcsinAntiderivQ 2 :=
  (hasDerivAt_arcsinAntiderivP_pow_mul_centralBinomReciprocalH (l := 2) (by decide)).1

/-- Positive test for `hasDerivAt_arcsinAntiderivT_pow_mul_centralBinomReciprocalH` at `l = 0`,
`x = 1`, with explicit polynomial `T = 0` (`S₀ = 8`). -/
example :
    HasDerivAt (fun y : ℝ => aeval y (0 : ℚ[X]) * √y +
        Real.arcsin (√y / 2) / √(4 - y) * aeval y (arcsinAntiderivS 0))
      ((1 : ℝ) ^ 0 / √1 * centralBinomReciprocalH 1) 1 := by
  refine (hasDerivAt_arcsinAntiderivT_pow_mul_centralBinomReciprocalH 0).2 0 ?_ 1
    (by norm_num) (by norm_num)
  simp [arcsinAntiderivS, arcsinAntiderivSCoeff, map_ofNat]

/-- Positive test for `hasDerivAt_arcsinAntiderivT_pow_mul_centralBinomReciprocalH` at `l = 1`,
`x = 2`, with explicit polynomial `T = -16` (`S₁ = 64 - 8 X`). -/
example :
    HasDerivAt (fun y : ℝ => aeval y (C (-16) : ℚ[X]) * √y +
        Real.arcsin (√y / 2) / √(4 - y) * aeval y (arcsinAntiderivS 1))
      ((2 : ℝ) ^ 1 / √2 * centralBinomReciprocalH 2) 2 := by
  refine (hasDerivAt_arcsinAntiderivT_pow_mul_centralBinomReciprocalH 1).2 (C (-16)) ?_ 2
    (by norm_num) (by norm_num)
  simp only [arcsinAntiderivS, arcsinAntiderivSCoeff, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [map_ofNat]
  ring

/-- Negative boundary test: `l = 0` is excluded from
`hasDerivAt_arcsinAntiderivP_pow_mul_centralBinomReciprocalH` because `Q₀ = 8` makes the ODE
`2(4 - X) P' = 8 - 8 = 0` force `P = 0`, whereas the derivative formula requires `C₀ = -4` and
at `l = 1` the wrong polynomial `P = 0` fails the defining ODE `2(4 - X) P' = 8 X - Q₁`. -/
example : 2 * (C 4 - X) * derivative (0 : ℚ[X]) ≠ 8 * X ^ 1 - arcsinAntiderivQ 1 := by
  intro h
  have h0 := congrArg (eval (0 : ℚ)) h
  simp [arcsinAntiderivQ, arcsinAntiderivQCoeff, Finset.sum_range_succ] at h0

/-- Negative boundary test: at `l = 1`, `T = 0` does not satisfy the defining ODE
`(4 - X)(2 X T' + T) = 8 X - S₁`. -/
example : (C 4 - X) * (2 * X * derivative (0 : ℚ[X]) + 0) ≠ 8 * X ^ 1 - arcsinAntiderivS 1 := by
  intro h
  have h0 := congrArg (eval (0 : ℚ)) h
  simp [arcsinAntiderivS, arcsinAntiderivSCoeff, Finset.sum_range_succ] at h0
  norm_num at h0

end MathlibExtTest.Combinatorics.Enumerative.CentralBinomialReciprocalMultisectionComplete
