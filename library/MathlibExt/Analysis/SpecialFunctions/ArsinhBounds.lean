/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Logarithmic bounds for `arsinh`

The inverse hyperbolic sine lies between two logarithms: `log (2x) ≤ arsinh x` for `x > 0`,
and `arsinh x ≤ log (2x + 1)` for `x ≥ 0`. Both bounds follow from
`arsinh x = log (x + √(1 + x²))` and `x ≤ √(1 + x²) ≤ 1 + x` for `x ≥ 0`; they show that
`arsinh x - log (2x)` stays bounded as `x → ∞`.

## Main results

* `Real.log_two_mul_le_arsinh`: `log (2x) ≤ arsinh x` for `x > 0`.
* `Real.arsinh_le_log_two_mul_add_one`: `arsinh x ≤ log (2x + 1)` for `x ≥ 0`.
-/

@[expose] public section

namespace Real

/-- **Logarithmic lower bound for `arsinh`.** For `x > 0`, `log (2x) ≤ arsinh x`.

Source: derived here from `arsinh x = log (x + √(1 + x²))`. -/
theorem log_two_mul_le_arsinh {x : ℝ} (hx : 0 < x) : log (2 * x) ≤ arsinh x := by
  rw [arsinh]
  have : x ≤ √(1 + x ^ 2) := (le_sqrt hx.le (by positivity)).2 (by linarith)
  exact log_le_log (by positivity) (by linarith)

/-- **Logarithmic upper bound for `arsinh`.** For `x ≥ 0`, `arsinh x ≤ log (2x + 1)`.

Source: derived here from `arsinh x = log (x + √(1 + x²))`. -/
theorem arsinh_le_log_two_mul_add_one {x : ℝ} (hx : 0 ≤ x) : arsinh x ≤ log (2 * x + 1) := by
  rw [arsinh]
  have : √(1 + x ^ 2) ≤ 1 + x := (sqrt_le_left (by positivity)).2 (by nlinarith)
  exact log_le_log (by positivity) (by linarith)

end Real
