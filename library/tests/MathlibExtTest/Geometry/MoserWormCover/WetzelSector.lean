/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserWormCover.WetzelSector

/-! # Tests for the thirty-degree sector cover -/

open MoserConvexWormCoverConstant

example : CoversEveryUnitArc wetzelSector := wetzelSectorCovers_holds

-- The witness uses one direct motion for the entire parameter interval.
example (γ : UnitArc) : ∃ θ : ℝ, ∃ c : ℂ, ∀ t : ArcParameter,
    let z := Complex.exp (θ * Complex.I) * γ.path t + c
    ‖z‖ ≤ 1 ∧ 0 ≤ z.re ∧ |z.im| ≤ Real.tan (Real.pi / 12) * z.re :=
  wetzelSectorCovers_holds γ

-- The two ends of a unit radius are included, even though both are boundary points.
example : (0 : ℂ) ∈ wetzelSector ∧ (1 : ℂ) ∈ wetzelSector := by
  have ht : 0 ≤ Real.tan (Real.pi / 12) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  simp [wetzelSector, ht]
