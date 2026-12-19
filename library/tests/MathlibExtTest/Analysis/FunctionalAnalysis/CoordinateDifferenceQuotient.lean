/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the coordinate difference quotients

* On $\mathbb{R}^2$, for every step $h \ne 0$, the linear function $u(x) = 3x_0 + 5x_1$ has
  $D^h u(x) = (3, 5)$ at every point $x$.
* The function $u(x) = x_0^2$ has $D^h u(x) = (2x_0 + h, 0)$ for every step $h \ne 0$.
* For the step $h = 0$, division by zero is read as $0$, so $D^0 u(x) = 0$.
-/

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted
open MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient

namespace MathlibExtTest.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient

/-- The linear function `u(x) = 3 x₀ + 5 x₁` on `ℝ²` has the difference quotients `(3, 5)`
for every step `h ≠ 0`. -/
example (h : ℝ) (hh : h ≠ 0) (x : Rn 2) :
    coordDiffQuotient 2 (fun y => 3 * y 0 + 5 * y 1) h x = WithLp.toLp 2 ![3, 5] := by
  ext j
  rw [coordDiffQuotient_apply]
  fin_cases j
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

/-- The function `u(x) = x₀²` on `ℝ²` has the difference quotients `(2 x₀ + h, 0)` for every
step `h ≠ 0`. -/
example (h : ℝ) (hh : h ≠ 0) (x : Rn 2) :
    coordDiffQuotient 2 (fun y => y 0 ^ 2) h x = WithLp.toLp 2 ![2 * x 0 + h, 0] := by
  ext j
  rw [coordDiffQuotient_apply]
  fin_cases j
  · simp
    field_simp
    ring
  · simp

/-- With the step `h = 0`, division by zero is read as `0`, so every quotient is `0`. -/
example (n : ℕ) (u : Rn n → ℝ) (x : Rn n) : coordDiffQuotient n u 0 x = 0 := by
  ext j
  simp [coordDiffQuotient_apply]

end MathlibExtTest.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient
