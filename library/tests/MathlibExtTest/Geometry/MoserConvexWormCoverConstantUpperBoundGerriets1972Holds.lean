/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundGerriets1972Holds

/-!
# Tests for Gerriets' bound on the convex worm cover constant
-/

open MeasureTheory MoserConvexWormCoverConstant

example : convexWormCoverConstant ≤ (3214 : ℝ) / 10000 :=
  upperBoundGerriets1972_holds

example : nonconvexWormCoverConstant ≤ (3214 : ℝ) / 10000 :=
  nonconvex_le_convex.trans upperBoundGerriets1972_holds

example : ∃ Ω : Set ℂ, IsConvexUniversalCover Ω ∧ volume Ω < ENNReal.ofReal (161 / 500) := by
  have h : convexCoverAreaInfimum.toReal < 161 / 500 :=
    lt_of_le_of_lt upperBoundGerriets1972_holds (by norm_num)
  have hInf : convexCoverAreaInfimum < ENNReal.ofReal (161 / 500) := by
    rw [← ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr h
  obtain ⟨_, ⟨Ω, hΩ, rfl⟩, harea⟩ := sInf_lt_iff.mp hInf
  exact ⟨Ω, hΩ, harea⟩
