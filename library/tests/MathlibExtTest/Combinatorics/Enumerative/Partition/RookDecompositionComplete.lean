/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.RookDecompositionComplete
import MathlibExt.Combinatorics.Enumerative.Partition.RookThreeFormula

/-! # Tests for complete rook decomposition generating functions and rank-four formulas -/

open MetaMathlibExt PowerSeries

-- Positive test for `maxRookPartitionCount_three_recurrence`: at n = 15 > 14, the recurrence
-- reproduces the nonzero value R_3(15) = 82 from R_3(10..14).
example : (maxRookPartitionCount 3 15 : ℤ) = 82 ∧
    (maxRookPartitionCount 3 15 : ℤ) =
      2 * maxRookPartitionCount 3 14 - maxRookPartitionCount 3 13 +
        maxRookPartitionCount 3 12 - 2 * maxRookPartitionCount 3 11 +
        maxRookPartitionCount 3 10 := by
  refine ⟨?_, maxRookPartitionCount_three_recurrence 15 (by decide)⟩
  exact maxRookPartitionCount_three_formula 5 0 (by decide)

-- Negative boundary test for `maxRookPartitionCount_three_recurrence`: at n = 14 (violating
-- 14 < n), the recurrence fails because the X^14 coefficient of the numerator of R_3 is 1 ≠ 0.
example : (maxRookPartitionCount 3 14 : ℤ) ≠
    2 * maxRookPartitionCount 3 13 - maxRookPartitionCount 3 12 +
      maxRookPartitionCount 3 11 - 2 * maxRookPartitionCount 3 10 +
      maxRookPartitionCount 3 9 := by
  have hgen := maxRookPartitionCount_three_genFun
  have hden : (1 - (X : ℤ⟦X⟧)) ^ 3 * (1 + X + X ^ 2) =
      1 - C 2 * X + X ^ 2 - X ^ 3 + C 2 * X ^ 4 - X ^ 5 := by
    simp only [map_ofNat]; ring
  have hrhs : (X : ℤ⟦X⟧) ^ 6 *
      (1 + 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 - X ^ 6 - X ^ 7 + X ^ 8) =
      X ^ 6 + C 2 * X ^ 7 + X ^ 8 + C 2 * X ^ 9 - X ^ 10 - X ^ 12 - X ^ 13 + X ^ 14 := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs] at hgen
  have h14 := congrArg (coeff 14) hgen
  have hexp (f : ℤ⟦X⟧) :
      (1 - C 2 * X + X ^ 2 - X ^ 3 + C 2 * X ^ 4 - X ^ 5) * f =
        f - C 2 * (X ^ 1 * f) + X ^ 2 * f - X ^ 3 * f + C 2 * (X ^ 4 * f) - X ^ 5 * f := by
    ring
  rw [hexp] at h14
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk] at h14
  simp only [Nat.reduceLeDiff, Nat.reduceSub, ↓reduceIte, Nat.reduceEqDiff,
    mul_zero, add_zero, zero_add, sub_zero] at h14
  omega

-- Positive test for `maxRookPartitionCount_four_genFun`: extracting coefficients at X^10 and X^11
-- yields the nonzero counts R_4(10) = 1 and R_4(11) = 5.
example : (maxRookPartitionCount 4 10 : ℤ) = 1 ∧ (maxRookPartitionCount 4 11 : ℤ) = 5 := by
  have hgen := maxRookPartitionCount_four_genFun
  have hden : (1 - (X : ℤ⟦X⟧)) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) =
      1 - X - X ^ 2 + C 2 * X ^ 5 - X ^ 8 - X ^ 9 + X ^ 10 := by
    simp only [map_ofNat]; ring
  have hrhs : (X : ℤ⟦X⟧) ^ 10 *
      (1 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5 - 5 * X ^ 7 -
        5 * X ^ 8 - 5 * X ^ 9 + X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 - X ^ 16) =
      X ^ 10 + C 4 * X ^ 11 + C 6 * X ^ 12 + C 7 * X ^ 13 + C 6 * X ^ 14 + C 2 * X ^ 15 -
        C 5 * X ^ 17 - C 5 * X ^ 18 - C 5 * X ^ 19 + X ^ 21 + C 3 * X ^ 22 + C 2 * X ^ 23 -
        X ^ 26 := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs] at hgen
  have hexp (f : ℤ⟦X⟧) :
      (1 - X - X ^ 2 + C 2 * X ^ 5 - X ^ 8 - X ^ 9 + X ^ 10) * f =
        f - X ^ 1 * f - X ^ 2 * f + C 2 * (X ^ 5 * f) - X ^ 8 * f - X ^ 9 * f + X ^ 10 * f := by
    ring
  rw [hexp] at hgen
  have hc (k : ℕ) := congrArg (coeff k) hgen
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk] at hc
  have hzero : ∀ k < 10, (maxRookPartitionCount 4 k : ℤ) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hck := hc k
      have hprev (d : ℕ) (hd : 0 < d) :
          (if d ≤ k then (maxRookPartitionCount 4 (k - d) : ℤ) else 0) = 0 := by
        split_ifs with h
        · exact ih (k - d) (by omega) (by omega)
        · rfl
      have hne (m : ℕ) (hm : 10 ≤ m) : ¬ k = m := by omega
      rw [hprev 1 (by decide), hprev 2 (by decide), hprev 5 (by decide), hprev 8 (by decide),
        hprev 9 (by decide), hprev 10 (by decide)] at hck
      simp only [hne 10 (by decide), hne 11 (by decide), hne 12 (by decide), hne 13 (by decide),
        hne 14 (by decide), hne 15 (by decide), hne 17 (by decide), hne 18 (by decide),
        hne 19 (by decide), hne 21 (by decide), hne 22 (by decide), hne 23 (by decide),
        hne 26 (by decide), ↓reduceIte, mul_zero, add_zero, sub_zero] at hck
      exact hck
  have h10 := hc 10
  have h11 := hc 11
  simp only [Nat.reduceLeDiff, Nat.reduceSub, ↓reduceIte, Nat.reduceEqDiff,
    hzero 0 (by decide), hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide),
    hzero 5 (by decide), hzero 6 (by decide), hzero 8 (by decide), hzero 9 (by decide),
    mul_zero, mul_one, add_zero, zero_add, sub_zero] at h10 h11
  omega

-- Positive test for `maxRookPartitionCount_five_genFun`: extracting coefficients at X^15 and X^16
-- yields the nonzero counts R_5(15) = 1 and R_5(16) = 6.
example : (maxRookPartitionCount 5 15 : ℤ) = 1 ∧ (maxRookPartitionCount 5 16 : ℤ) = 6 := by
  have hgen := maxRookPartitionCount_five_genFun
  have hden : (1 - (X : ℤ⟦X⟧)) ^ 2 * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) =
      1 - C 2 * X + X ^ 2 - X ^ 3 + X ^ 4 + X ^ 6 - X ^ 8 - X ^ 10 + X ^ 11 - X ^ 12 +
        C 2 * X ^ 13 - X ^ 14 := by
    simp only [map_ofNat]; ring
  have hrhs : (X : ℤ⟦X⟧) ^ 15 *
      (1 + 4 * X + 6 * X ^ 2 + 8 * X ^ 3 + 8 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 -
        5 * X ^ 7 - 5 * X ^ 8 - 10 * X ^ 9 - 7 * X ^ 10 - 5 * X ^ 11 + 4 * X ^ 13 +
        6 * X ^ 14 + 7 * X ^ 15 + 2 * X ^ 17 - 4 * X ^ 18 - X ^ 19 - X ^ 20 - X ^ 21 +
        X ^ 22 - X ^ 23 + X ^ 24) =
      X ^ 15 + C 4 * X ^ 16 + C 6 * X ^ 17 + C 8 * X ^ 18 + C 8 * X ^ 19 + C 4 * X ^ 20 +
        C 4 * X ^ 21 - C 5 * X ^ 22 - C 5 * X ^ 23 - C 10 * X ^ 24 - C 7 * X ^ 25 -
        C 5 * X ^ 26 + C 4 * X ^ 28 + C 6 * X ^ 29 + C 7 * X ^ 30 + C 2 * X ^ 32 -
        C 4 * X ^ 33 - X ^ 34 - X ^ 35 - X ^ 36 + X ^ 37 - X ^ 38 + X ^ 39 := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs] at hgen
  have hexp (f : ℤ⟦X⟧) :
      (1 - C 2 * X + X ^ 2 - X ^ 3 + X ^ 4 + X ^ 6 - X ^ 8 - X ^ 10 + X ^ 11 - X ^ 12 +
          C 2 * X ^ 13 - X ^ 14) * f =
        f - C 2 * (X ^ 1 * f) + X ^ 2 * f - X ^ 3 * f + X ^ 4 * f + X ^ 6 * f -
          X ^ 8 * f - X ^ 10 * f + X ^ 11 * f - X ^ 12 * f + C 2 * (X ^ 13 * f) -
          X ^ 14 * f := by
    ring
  rw [hexp] at hgen
  have hc (k : ℕ) := congrArg (coeff k) hgen
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk] at hc
  have hzero : ∀ k < 15, (maxRookPartitionCount 5 k : ℤ) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hck := hc k
      have hprev (d : ℕ) (hd : 0 < d) :
          (if d ≤ k then (maxRookPartitionCount 5 (k - d) : ℤ) else 0) = 0 := by
        split_ifs with h
        · exact ih (k - d) (by omega) (by omega)
        · rfl
      have hne (m : ℕ) (hm : 15 ≤ m) : ¬ k = m := by omega
      rw [hprev 1 (by decide), hprev 2 (by decide), hprev 3 (by decide), hprev 4 (by decide),
        hprev 6 (by decide), hprev 8 (by decide), hprev 10 (by decide), hprev 11 (by decide),
        hprev 12 (by decide), hprev 13 (by decide), hprev 14 (by decide)] at hck
      simp only [hne 15 (by decide), hne 16 (by decide), hne 17 (by decide), hne 18 (by decide),
        hne 19 (by decide), hne 20 (by decide), hne 21 (by decide), hne 22 (by decide),
        hne 23 (by decide), hne 24 (by decide), hne 25 (by decide), hne 26 (by decide),
        hne 28 (by decide), hne 29 (by decide), hne 30 (by decide), hne 32 (by decide),
        hne 33 (by decide), hne 34 (by decide), hne 35 (by decide), hne 36 (by decide),
        hne 37 (by decide), hne 38 (by decide), hne 39 (by decide),
        ↓reduceIte, mul_zero, add_zero, sub_zero] at hck
      exact hck
  have h15 := hc 15
  have h16 := hc 16
  simp only [Nat.reduceLeDiff, Nat.reduceSub, ↓reduceIte, Nat.reduceEqDiff,
    hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide), hzero 4 (by decide),
    hzero 5 (by decide), hzero 6 (by decide), hzero 7 (by decide), hzero 8 (by decide),
    hzero 9 (by decide), hzero 10 (by decide), hzero 11 (by decide), hzero 12 (by decide),
    hzero 13 (by decide), hzero 14 (by decide),
    mul_zero, mul_one, add_zero, zero_add, sub_zero] at h15 h16
  omega

-- Positive test for `maxRookPartitionCount_four_formula`: check nonzero values at n = 17 and 24.
example : (maxRookPartitionCount 4 17 : ℤ) = 135 ∧ (maxRookPartitionCount 4 24 : ℤ) = 651 := by
  have h17 := maxRookPartitionCount_four_formula 1 5 (by decide)
  have h24 := maxRookPartitionCount_four_formula 2 0 (by decide)
  exact ⟨h17, h24⟩

-- Negative boundary test for `maxRookPartitionCount_four_formula`: at n = 16 = 12 * 1 + 4
-- (violating 16 < 12 * m + a), R_4(16) = 98 whereas the quasi-polynomial evaluates to 99.
example :
    (maxRookPartitionCount 4 (12 * 1 + (4 : Fin 12)) : ℤ) ≠
      192 * (1 : ℤ) ^ 3 +
        ![-264, -216, -168, -120, -72, -24, 24, 72, 120, 168, 216, 264] (4 : Fin 12) * (1 : ℤ) ^ 2 +
        ![87, 44, 15, -12, -25, -36, -33, -28, -9, 12, 47, 84] (4 : Fin 12) * 1 +
        ![-3, 5, 5, 7, 4, 3, -2, -3, -5, -5, -3, 3] (4 : Fin 12) := by
  have hgen := maxRookPartitionCount_four_genFun
  have hden : (1 - (X : ℤ⟦X⟧)) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) =
      1 - X - X ^ 2 + C 2 * X ^ 5 - X ^ 8 - X ^ 9 + X ^ 10 := by
    simp only [map_ofNat]; ring
  have hrhs : (X : ℤ⟦X⟧) ^ 10 *
      (1 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5 - 5 * X ^ 7 -
        5 * X ^ 8 - 5 * X ^ 9 + X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 - X ^ 16) =
      X ^ 10 + C 4 * X ^ 11 + C 6 * X ^ 12 + C 7 * X ^ 13 + C 6 * X ^ 14 + C 2 * X ^ 15 -
        C 5 * X ^ 17 - C 5 * X ^ 18 - C 5 * X ^ 19 + X ^ 21 + C 3 * X ^ 22 + C 2 * X ^ 23 -
        X ^ 26 := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs] at hgen
  have hexp (f : ℤ⟦X⟧) :
      (1 - X - X ^ 2 + C 2 * X ^ 5 - X ^ 8 - X ^ 9 + X ^ 10) * f =
        f - X ^ 1 * f - X ^ 2 * f + C 2 * (X ^ 5 * f) - X ^ 8 * f - X ^ 9 * f + X ^ 10 * f := by
    ring
  rw [hexp] at hgen
  have h26 := congrArg (coeff 26) hgen
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk] at h26
  simp only [Nat.reduceLeDiff, Nat.reduceSub, ↓reduceIte, Nat.reduceEqDiff,
    mul_zero, add_zero, sub_zero, zero_sub] at h26
  have h17 : (maxRookPartitionCount 4 17 : ℤ) = 135 :=
    maxRookPartitionCount_four_formula 1 5 (by decide)
  have h18 : (maxRookPartitionCount 4 18 : ℤ) = 181 :=
    maxRookPartitionCount_four_formula 1 6 (by decide)
  have h21 : (maxRookPartitionCount 4 21 : ℤ) = 367 :=
    maxRookPartitionCount_four_formula 1 9 (by decide)
  have h24 : (maxRookPartitionCount 4 24 : ℤ) = 651 :=
    maxRookPartitionCount_four_formula 2 0 (by decide)
  have h25 : (maxRookPartitionCount 4 25 : ℤ) = 765 :=
    maxRookPartitionCount_four_formula 2 1 (by decide)
  have h26f : (maxRookPartitionCount 4 26 : ℤ) = 899 :=
    maxRookPartitionCount_four_formula 2 2 (by decide)
  change (maxRookPartitionCount 4 16 : ℤ) ≠ 99
  omega

-- Positive test for `maxRookPartitionCount_four_modEq`: R_4(17 + 12 * 5) ≡ R_4(17) [MOD 5].
example : maxRookPartitionCount 4 (17 + 12 * 5) ≡ maxRookPartitionCount 4 17 [MOD 5] :=
  maxRookPartitionCount_four_modEq 5 17 (by decide) (by decide)

-- Positive test for `maxRookPartitionCount_four_isEquivalent`: the ratio R_4(n) / (n^3 / 9) → 1.
example : Filter.Tendsto (fun n : ℕ => (maxRookPartitionCount 4 n : ℝ) / ((n : ℝ) ^ 3 / 9))
    Filter.atTop (nhds 1) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp maxRookPartitionCount_four_isEquivalent
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  positivity
