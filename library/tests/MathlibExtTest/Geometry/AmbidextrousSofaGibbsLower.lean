/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AmbidextrousSofaGibbsLower

open MeasureTheory MovingSofa

-- A strict weakening gives an actual sofa, not just a bound on a supremum.
example : ∃ K : Set ℂ, IsAmbidextrousSofa K ∧ ENNReal.ofReal ((41 : ℝ) / 25) < volume K := by
  by_contra! h
  have hle : ambidextrousOptimalArea ≤ ENNReal.ofReal ((41 : ℝ) / 25) :=
    iSup_le fun K ↦ iSup_le fun hK ↦ h K hK
  have hnum := (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (41 : ℝ) / 25)).mp
    (AmbidextrousSofaWanted.gibbs_lower.trans hle)
  norm_num at hnum
