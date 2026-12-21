/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundGerrietsPoole1974Holds

/-!
# Consequences of the Gerriets–Poole bound
-/

open MeasureTheory MoserConvexWormCoverConstant

example : nonconvexWormCoverConstant < 287 / 1000 := by
  have h : convexWormCoverConstant ≤ 28610 / 100000 := upperBoundGerrietsPoole1974_holds
  exact nonconvex_le_convex.trans_lt (h.trans_lt (by norm_num))

example : ∃ Ω : Set ℂ, IsConvexUniversalCover Ω ∧
    volume Ω ≤ ENNReal.ofReal (2861 / 10000 : ℝ) := by
  obtain ⟨Ω, hc, hv⟩ := minimalConvexCoverExists_holds
  refine ⟨Ω, hc, hv.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h : convexWormCoverConstant ≤ 28610 / 100000 := upperBoundGerrietsPoole1974_holds
  linarith
