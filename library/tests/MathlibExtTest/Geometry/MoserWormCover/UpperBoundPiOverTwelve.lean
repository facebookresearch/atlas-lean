/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverTwelve

/-! # Tests for the convex worm cover constant being at most π/12 -/

open MeasureTheory
open MoserConvexWormCoverConstant

-- The claim unfolds to the bound on the convex worm cover constant.
example : convexWormCoverConstant ≤ Real.pi / 12 := upperBoundPiOverTwelve_holds

-- The bound is the area of a convex universal cover, not a looser estimate.
example : ∃ Ω : Set ℂ, IsConvexUniversalCover Ω ∧ volume Ω = ENNReal.ofReal (Real.pi / 12) :=
  ⟨wetzelSector, wetzelSector_isConvexUniversalCover, wetzelSector_volume⟩

-- Twelve sectors of angle 30° have the area of the closed unit disk.
example : 12 * volume wetzelSector = volume (Metric.closedBall (0 : ℂ) 1) := by
  rw [wetzelSector_volume, Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring
