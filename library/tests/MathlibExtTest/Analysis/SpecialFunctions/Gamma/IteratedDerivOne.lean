/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.IteratedDerivOne

/-!
# The derivatives of the Gamma function at `1`: API checks
-/

@[expose] public section

open MeasureTheory Set

#check @Complex.iteratedDeriv_Gamma_one_two_three_four

/-- The second logarithmic moment of the exponential distribution. -/
example : ∫ t in Ioi (0 : ℝ), Real.log t ^ 2 * Real.exp (-t) =
    Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 :=
  Complex.integral_log_pow_mul_exp_neg_two_three_four.1
