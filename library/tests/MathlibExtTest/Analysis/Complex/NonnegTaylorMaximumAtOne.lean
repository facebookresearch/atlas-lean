/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.NonnegTaylorMaximumAtOne
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for the maximum at one for nonnegative Taylor data -/

open MathlibExt.Analysis.Complex

namespace MathlibExtTest.Analysis.Complex.NonnegTaylorMaximumAtOne

-- The exponential has nonnegative Taylor data on the whole plane, so on the closed unit disc its
-- modulus is at most its value at `1`, which is real.
example : (Complex.exp 1).im = 0 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Complex.exp z‖ ≤ (Complex.exp 1).re :=
  norm_le_re_one_of_iteratedDeriv_nonneg isOpen_univ (Set.subset_univ _)
    Complex.differentiable_exp.differentiableOn
    fun n ↦ by simp [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

-- At `z = -1` this gives `exp (-1) ≤ exp 1`.
example : ‖Complex.exp (-1)‖ ≤ (Complex.exp 1).re :=
  (norm_le_re_one_of_iteratedDeriv_nonneg isOpen_univ (Set.subset_univ _)
    Complex.differentiable_exp.differentiableOn
    fun n ↦ by simp [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]).2 (-1) (by simp)

end MathlibExtTest.Analysis.Complex.NonnegTaylorMaximumAtOne
