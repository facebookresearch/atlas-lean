/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Comparing decay factors in Thorp sweep estimates

A common upper bound on the moment parameters can replace each parameter in the
power of the dimension without decreasing that power.
-/

namespace ProbabilityTheory.ThorpSweep

/-- For a real base `D ≥ 1` and real parameters `0 < p ≤ q`, the decay factor
`D ^ (-3 / (4 * p))` is at most `D ^ (-3 / (4 * q))`.

Source: Mathlib, `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`,
`Real.rpow_le_rpow_of_exponent_le` (v4.36.0, lines 617–619), for monotonicity in the
exponent. The comparison of the two exponents is derived here. -/
public theorem decay_factor_le {D p q : ℝ} (hD : 1 ≤ D) (hp : 0 < p) (hpq : p ≤ q) :
    D ^ (-3 / (4 * p)) ≤ D ^ (-3 / (4 * q)) := by
  apply Real.rpow_le_rpow_of_exponent_le hD
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left hpq (by norm_num))

end ProbabilityTheory.ThorpSweep
