/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.GFPCatalanIdentities
import Mathlib.Tactic.NormNum

/-! # Small-index checks for the Lucas binomial expansion -/

namespace MetaMathlibExt

open Polynomial Finset

example (p g : ℤ[X]) :
    C 2 * generalizedFibonacciPolynomial (C 1) p (C 2 * p) g 1 = C 2 * p := by
  rw [gfp_lucas_eq_sum_choose (by decide : (2 : ℤ) * 1 = 2) rfl g (by decide)]
  norm_num [sum_range_succ]

-- At the even index the final term has no factor of d.
example (p g : ℤ[X]) :
    C 2 * generalizedFibonacciPolynomial (C 1) p (C 2 * p) g 4 =
      (C 2 * p) ^ 4 + 4 * (C 2 * p) ^ 2 * g + 2 * g ^ 2 := by
  rw [gfp_lucas_eq_sum_choose (by decide : (2 : ℤ) * 1 = 2) rfl g (by decide)]
  norm_num [sum_range_succ, Nat.choose]

-- At the odd index the final term still has a factor of d.
example (p g : ℤ[X]) :
    C (-2) * generalizedFibonacciPolynomial (C (-1)) p (C (-2) * p) g 5 =
      (C (-2) * p) ^ 5 + 5 * (C (-2) * p) ^ 3 * g + 5 * (C (-2) * p) * g ^ 2 := by
  rw [gfp_lucas_eq_sum_choose (by decide : (-2 : ℤ) * (-1) = 2) rfl g (by decide)]
  norm_num [sum_range_succ, Nat.choose]

end MetaMathlibExt
