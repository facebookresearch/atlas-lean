/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticSurdQuotients

-- √7 = [2;1,1,1,4,…]: the first complete quotient is (2 + √7)/3.
example : GenContFract.surdCFStep 7 (0, 1) = (2, 3) := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have hpos := Real.sqrt_nonneg (7 : ℝ)
  have h : ⌊√(7 : ℝ)⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  norm_num [GenContFract.surdCFStep, h]

-- The transition theorem also accepts a negative denominator.
example (n : ℕ) : ((GenContFract.surdCFStep 2)^[n] (0, -1)).2 ≠ 0 :=
  (GenContFract.surdCFStep_iterate (D := 2) (by decide) (by decide +kernel) (0, -1) (by decide)
    (by decide) n).1

-- The square root itself is not purely periodic, although its tail is.
example : ¬∃ l : ℕ, 0 < l ∧ (fun x : ℝ ↦ (Int.fract x)⁻¹)^[l] (√2) = √2 := by
  simpa using (GenContFract.purely_periodic_surd_iff (D := 2) (P := 0) (Q := 1)
    (by decide) (by decide +kernel) one_ne_zero (one_dvd _)).not.mpr (by
      norm_num)

-- The last digit of the minimal period for √7 is 4.
example : let f := fun x : ℝ ↦ (Int.fract x)⁻¹
    ⌊f^[Function.minimalPeriod f (f (√7))] (√7)⌋ = 4 := by
  have h := (GenContFract.sqrt_period_palindrome (D := 7) (by decide) (by decide +kernel)).2.1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have hn := Real.sqrt_nonneg (7 : ℝ)
  have hf : ⌊√(7 : ℝ)⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa [hf] using h
