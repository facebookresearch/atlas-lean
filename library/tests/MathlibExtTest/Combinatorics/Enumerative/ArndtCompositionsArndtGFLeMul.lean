/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.ArndtCompositionsArndtGFLeMul

/-!
# Tests for bounded Arndt generating functions

The new identity determines the series at bounds zero and one and the reduced
singleton/pair equation at bound three. The latter gives the weight-five coefficient,
including two distinct singleton extensions of descending pairs.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez,
*Arndt Compositions with Restricted Parts, Palindromes, and Colored Variants*,
Journal of Integer Sequences 28 (2025), Article 25.3.6, Corollary 5.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.ArndtCompositionsArndtGFLeMul

open MetaMathlibExt PowerSeries

private lemma geometric_factor_ne_zero :
    (1 - X ^ 2) * (1 - X) ≠ (0 : PowerSeries (Polynomial ℤ)) := by
  intro h
  have hc := congrArg constantCoeff h
  norm_num at hc

private theorem bound_zero : arndtGF (fun i => i ≤ 0) = 1 := by
  apply mul_right_cancel₀ geometric_factor_ne_zero
  have h := arndtGF_le_mul 0
  norm_num at h
  convert h using 1 <;> ring

private theorem bound_one : arndtGF (fun i => i ≤ 1) = 1 + X * C Polynomial.X := by
  apply mul_right_cancel₀ geometric_factor_ne_zero
  have h := arndtGF_le_mul 1
  norm_num at h
  convert h using 1 <;> ring

private theorem bound_three :
    arndtGF (fun i => i ≤ 3) * (1 - (X ^ 3 + X ^ 4 + X ^ 5) * C (Polynomial.X ^ 2)) =
      1 + (X + X ^ 2 + X ^ 3) * C Polynomial.X := by
  apply mul_right_cancel₀ geometric_factor_ne_zero
  have h := arndtGF_le_mul 3
  norm_num at h
  simp only [map_pow]
  convert h using 1 <;> ring

private theorem bound_three_weight_five :
    coeff 5 (arndtGF (fun i => i ≤ 3)) = Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by
  have h := bound_three
  have hr : arndtGF (fun i => i ≤ 3) -
      C (Polynomial.X ^ 2) * (arndtGF (fun i => i ≤ 3) * X ^ 3 + arndtGF (fun i => i ≤ 3) * X ^ 4 +
        arndtGF (fun i => i ≤ 3) * X ^ 5) =
      1 + C Polynomial.X * (X + X ^ 2 + X ^ 3) := by
    convert h using 1 <;> ring
  have step (n : ℕ) := congrArg (coeff n) hr
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_X,
    coeff_X_pow] at step
  have h0 : coeff 0 (arndtGF (fun i => i ≤ 3)) = 1 := by
    simpa using step 0
  have h1 : coeff 1 (arndtGF (fun i => i ≤ 3)) = Polynomial.X := by
    simpa using step 1
  have h2 : coeff 2 (arndtGF (fun i => i ≤ 3)) = Polynomial.X := by
    simpa using step 2
  have h5 := step 5
  simp [h0, h1, h2] at h5
  linear_combination h5

end MathlibExtTest.Combinatorics.Enumerative.ArndtCompositionsArndtGFLeMul
