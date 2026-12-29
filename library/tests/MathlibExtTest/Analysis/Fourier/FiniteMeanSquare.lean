/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FiniteMeanSquare

open MeasureTheory Set
open scoped FourierTransform

-- If the transform vanishes outside the band, the integrated squared error vanishes.
example {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hs : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) :
    (∫ x, ‖f x - 𝓕⁻ ((Icc (-1) 1).indicator (𝓕 f)) x‖ ^ 2) = 0 := by
  apply le_antisymm _ (integral_nonneg fun x => sq_nonneg _)
  simpa using Real.integral_norm_sub_fourierInv_indicator_sq_le hf hf₂ (B := 0)
    (M := 1) one_pos (fun t ht => by simp [hs t ht])
