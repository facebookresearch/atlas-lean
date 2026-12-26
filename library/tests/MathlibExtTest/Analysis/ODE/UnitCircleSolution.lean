/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.UnitCircleSolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the explicit solution tracing the unit circle

* The point `(0, 1)` of the unit circle is `γ(0)`, where the velocity is `(1, 0)`.
* The point `(1, 0)` lies on the circle, so it is `γ(t)` for some `t`.
-/

namespace MathlibExtTest.Analysis.ODE.UnitCircleSolution

open MathlibExt.Analysis.ODE.UnitCircleSolution
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (circle1)

/-- At `t = 0` the curve is at `(0, 1)` with velocity `(1, 0)`. -/
example : HasDerivAt (fun t : ℝ => (Real.sin t, Real.cos t)) ((1 : ℝ), (0 : ℝ)) 0 := by
  have h := (unitCircle_solution.2 0).1
  simpa using h

/-- The point `(1, 0)` of the unit circle is on the curve. -/
example : ∃ t : ℝ, (Real.sin t, Real.cos t) = ((1 : ℝ), (0 : ℝ)) := by
  have h : ((1 : ℝ), (0 : ℝ)) ∈ circle1 := by norm_num
  rw [← unitCircle_solution.1] at h
  exact h

end MathlibExtTest.Analysis.ODE.UnitCircleSolution
