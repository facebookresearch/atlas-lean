/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingSofa.FiveTurnBound

/-! # Tests for the upper bound on the moving sofa constant -/

example : MovingSofa.optimalArea ≤ ENNReal.ofReal ((237 : ℝ) / 100) :=
  MovingSofaWanted.kallus_romik_upper

-- The bound applies directly to every sofa, with no attainment hypothesis.
example (K : Set ℂ) (hK : MovingSofa.IsSofa K) :
    MeasureTheory.volume K ≤ ENNReal.ofReal ((237 : ℝ) / 100) := by
  refine le_trans ?_ MovingSofaWanted.kallus_romik_upper
  exact le_iSup_of_le K (le_iSup_of_le hK le_rfl)
