/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDiskData

open Complex Metric MetaMathlibExt

-- For reversed exclusion lines there are no high zeros, even on the outer circle.
example {f : ℂ → ℂ} {B E₂ E₁ T C t : ℝ} (h : HasLandauDiskBounds f B E₂ E₁ T C)
    (hr : E₁ ≤ E₂) (ht : T ≤ t) (ht' : 100 ≤ t) :
    ∀ w ∈ closedBall (B + t * I : ℂ) 8, f w ≠ 0 := by
  obtain ⟨S, hs, hi, -⟩ := h t 1 ht le_rfl (by simpa using ht')
  intro w hw he
  obtain ⟨hl, hr'⟩ := hi w ((hs w).mpr ⟨by simpa using hw, he⟩)
  exact (not_lt_of_ge hr) (hl.trans hr')
