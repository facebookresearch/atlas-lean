/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.SplitTrace

open scoped ComplexConjugate

-- The three other shifts can all be equal, even in characteristic two.
example {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h : χ ≠ 1) :
    ‖∑ x : F, χ x * χ (x + 1) * conj (χ (x + 1) ^ 2)‖ ≤
      3 * Real.sqrt (Fintype.card F) := by
  simpa only [add_zero, sq] using χ.norm_sum_four_shifts_le h
    (zero_ne_one : (0 : F) ≠ 1) zero_ne_one zero_ne_one
