/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.DigitWindow

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset

example : 8 / (8 / 3 + 1) + 1 = 3 := by
  apply quotient_hit
  rw [largePart_primeFactors, mem_filter]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [digit_test (by decide) (by decide) (by decide),
    Int.fract_div_natCast_eq_div_natCast_mod]
  norm_num [threshold]

example : threshold 5 3 = Int.fract ((5 : ℝ) / 3) := by
  have e := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := 5) (n := 3)
  norm_num [threshold] at e ⊢

example : 4 ∉ window 4 2 := by
  simp [window]
