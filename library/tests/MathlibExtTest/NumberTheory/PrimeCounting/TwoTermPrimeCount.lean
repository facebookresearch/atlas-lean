/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.TwoTermPrimeCount

open Filter Real MetaMathlibExt

-- Check the normalization used when summing over the first prime factor.
example : ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
    |(Nat.primeCounting ⌊exp T⌋₊ : ℝ) / exp T - (1 / T + 1 / T ^ 2)| ≤ C / T ^ 3 := by
  obtain ⟨C, _, h⟩ := primeCounting_two_terms
  refine ⟨C, ?_⟩
  filter_upwards [h] with T hT
  rw [show (Nat.primeCounting ⌊exp T⌋₊ : ℝ) / exp T - (1 / T + 1 / T ^ 2) =
      ((Nat.primeCounting ⌊exp T⌋₊ : ℝ) - exp T * (1 / T + 1 / T ^ 2)) / exp T by
        field_simp, abs_div, abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _)]
  exact hT.trans_eq (by ring)
