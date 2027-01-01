/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Discrepancy
import Mathlib.Tactic

open Real Finset MetaMathlibExt.SmoothShiftedPrimes
open scoped ArithmeticFunction.vonMangoldt

-- At the lower endpoint T = 1 the smoothed error vanishes for any moduli.
example (S : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, Λ n * (errorWeight S n * weight 1 n)) = 0 := by
  exact sum_eq_zero fun n _ ↦ by simp [weight, Real.log_natCast_nonneg]
