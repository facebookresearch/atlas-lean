/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1048.SmallDiameter

/-!
# Tests for the shrinking components of the sublevel sets of `zⁿ - rⁿ`

* For `r = 2`, eventually every component of `{z : ‖zⁿ - 2ⁿ‖ ≤ 1}` has diameter below `1`.
* The sublevel sets are nonempty, so the eventual bound is not vacuous: `r` itself lies in them.
-/

namespace MathlibExtTest.Analysis.ErdosProblem1048.SmallDiameter

open Polynomial MathlibExt.Analysis.ErdosProblem1048Wanted

/-- For `r = 2`, eventually every component of `{z : ‖zⁿ - 2ⁿ‖ ≤ 1}` has diameter below `1`. -/
example : ∀ᶠ n : ℕ in Filter.atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C (((2 : ℝ) : ℂ) ^ n) →
    ∀ z ∈ levelSet f, Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal 1 :=
  smallDiameter_holds 2 one_lt_two 1 one_pos

/-- The sublevel sets are nonempty, so the eventual bound is not vacuous: `r` itself lies in
them. -/
example (r : ℝ) (n : ℕ) : (r : ℂ) ∈ levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) := by
  simp [levelSet]

end MathlibExtTest.Analysis.ErdosProblem1048.SmallDiameter
