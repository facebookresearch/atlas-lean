/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.SmoothTerminalSeries

/-!
# The height-two series as a rational function

A nonempty gap below height two consists only of ones. Its length equals its capacity,
so its series is geometric in $qx$. Thus the terminal series at height two is
$x^2(1-qx)/((1-x)(1-(1+q)x))$ before any specialization of the capacity variable.
-/

namespace MathlibExtTest.SmoothTerminalSeries

open MetaMathlibExt MetaMathlibExt.SmoothTerminalSeries Finset LaurentPolynomial PowerSeries

private noncomputable abbrev Q : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.C (T 1)

private lemma gap_succ (n : ℕ) : coeff (n + 1) (gap 1) = T (n + 1 : ℕ) := by
  have h := ((smoothPlateauAreaDist_recurrence 2 2 (by decide) (by decide)).2
    (n + 1) (Nat.succ_pos _)).1
  simp only [gap, coeff_mk, h, Polynomial.toLaurent_X_pow, invert_T, ← T_add]
  congr 1; push_cast; ring

private lemma geometric : gap 1 * (1 - Q * X) = Q * X := by
  have hg : gap 1 = X * Q + X * (Q * gap 1) := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero => simp [gap, MetaMathlibExt.plateau_zero]
    | succ n =>
      rw [map_add, coeff_succ_X_mul, coeff_succ_X_mul, gap_succ]
      change _ = coeff n (PowerSeries.C (T 1 : LaurentPolynomial ℤ)) +
        coeff n (PowerSeries.C (T 1) * gap 1)
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
      cases n with
      | zero => simp [gap, MetaMathlibExt.plateau_zero]
      | succ n => rw [gap_succ, ← T_add]; simp; congr 1; omega
  linear_combination hg

example : (PowerSeries.mk fun n => Polynomial.toLaurent (smoothMaxEndCapacityDist n 2)) *
      (1 - X) * (1 - (1 + Q) * X) = X ^ 2 * (1 - Q * X) := by
  have h := smoothMaxEndCapacityDist_genFun 2 (by decide)
  change S 2 = X ^ 2 * ∏ j ∈ range 2, invOfUnit (denom j) 1 at h
  have hd : denom 1 * (1 - Q * X) = 1 - (1 + Q) * X := by
    dsimp only [denom]; linear_combination -X * geometric
  have h0 : denom 0 = 1 - X := by simp [denom, no_height]
  have cancel (j : ℕ) : invOfUnit (denom j) 1 * denom j = 1 :=
    invOfUnit_mul _ _ (by simp [denom])
  change S 2 * (1 - X) * _ = _
  rw [h, prod_range_succ, prod_range_one, ← h0, ← hd]
  calc _ = X ^ 2 * ((invOfUnit (denom 0) 1 * denom 0) * (invOfUnit (denom 1) 1 * denom 1)) *
        (1 - Q * X) := by ring
    _ = _ := by rw [cancel, cancel, one_mul, mul_one]

end MathlibExtTest.SmoothTerminalSeries
