/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.TrapezoidIncreasingPart
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A trapezoid estimate by the increasing part of the derivative: API checks
-/

@[expose] public section

open MetaMathlibExt

/-- For `h(x) = x²`, with `u(x) = 2x` and `v = 0`, the trapezoid rule with `N` unit steps
overestimates by at most `N/4` (the error is `N/6`). -/
example (a : ℝ) (N : ℕ) :
    trapezoidal_error (fun x => x ^ 2) N a (a + N) ≤ (2 * (a + N) - 2 * a) / 8 :=
  trapezoidal_error_le_sub_div_eight (h := fun x => x ^ 2) (u := fun x => 2 * x)
    (v := fun _ => 0) (fun x => by simpa using hasDerivAt_pow 2 x) (by fun_prop) continuous_const
    (fun x y hxy => by linarith) (fun _ _ _ => le_rfl) a N

#check @trapezoidal_error_le_sub_div_eight
