/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.TransportTwoLabels

/-!
# Tests for transport with a multiplicative source

* With `F = 1`, the function `exp(6xt² - 3t⁴)` solves the equation.
* A solution of class `C¹` that vanishes on the plane `t = 0` vanishes everywhere.
-/

namespace MathlibExtTest.Analysis.PDE.TransportTwoLabels

open MathlibExt.Analysis.PDE.TransportTwoLabels

/-- With `F = 1`, the function `exp(6xt² - 3t⁴)` solves the equation. -/
example (x y t : ℝ) :
    let u : ℝ × ℝ × ℝ → ℝ := fun p => Real.exp (6 * p.1 * p.2.2 ^ 2 - 3 * p.2.2 ^ 4) * 1
    fderiv ℝ u (x, y, t) (0, 0, 1) + 2 * t * fderiv ℝ u (x, y, t) (1, 0, 0) +
      x * fderiv ℝ u (x, y, t) (0, 1, 0) = 12 * x * t * u (x, y, t) :=
  (transport_solutions.1 (fun _ => 1) contDiff_const).2 x y t

/-- A solution of class `C¹` that vanishes on the plane `t = 0` vanishes everywhere. -/
example (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (hsol : ∀ x y t : ℝ, fderiv ℝ u (x, y, t) (0, 0, 1) + 2 * t * fderiv ℝ u (x, y, t) (1, 0, 0) +
      x * fderiv ℝ u (x, y, t) (0, 1, 0) = 12 * x * t * u (x, y, t))
    (h0 : ∀ x y : ℝ, u (x, y, 0) = 0) (p : ℝ × ℝ × ℝ) : u p = 0 := by
  obtain ⟨F, -, hF⟩ := transport_solutions.2.1 u hu hsol
  have hF0 : ∀ x y : ℝ, F (x, y) = 0 := fun x y => by
    rw [transport_solutions.2.2 F u hF x y, h0]
  rw [hF]
  simp [hF0]

end MathlibExtTest.Analysis.PDE.TransportTwoLabels
