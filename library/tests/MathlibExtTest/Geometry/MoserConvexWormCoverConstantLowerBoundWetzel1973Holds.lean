/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantLowerBoundWetzel1973Holds

/-!
# Consequences of Wetzel's lower bound
-/

open MeasureTheory Set MoserConvexWormCoverConstant

example : convexWormCoverConstant ∈ Icc (2194 / 10000) (34501 / 100000) :=
  ⟨lowerBoundWetzel1973_holds, upperBoundWetzel1973_holds⟩

example (Ω : Set ℂ) (h : IsConvexUniversalCover Ω) :
    ENNReal.ofReal (2194 / 10000) ≤ volume Ω := by
  have hl : 2194 / 10000 ≤ convexWormCoverConstant := lowerBoundWetzel1973_holds
  refine (ENNReal.ofReal_le_ofReal hl).trans ?_
  rw [convexWormCoverConstant, ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
  exact sInf_le (s := convexCoverAreas) ⟨Ω, h, rfl⟩
