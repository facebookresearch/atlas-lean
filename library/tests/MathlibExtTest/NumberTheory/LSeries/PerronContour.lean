/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.PerronContour

open MetaMathlibExt.Perron
open scoped FourierTransform

-- At zero bandwidth the logarithmic bound vanishes even for nonzero data.
example (σ : ℝ) : (∫ v, ‖𝓕⁻ (band (fun _ => 1) σ 0) v‖ ^ 2) = 0 := by
  have h := integral_norm_fourierInv_band_sq_le (F := fun _ => 1) (σ := σ) (A := 1)
    (M := 0) le_rfl continuous_const (fun t ht => by simp [abs_nonpos_iff.mp ht])
  exact le_antisymm (by simpa using h.2) (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
