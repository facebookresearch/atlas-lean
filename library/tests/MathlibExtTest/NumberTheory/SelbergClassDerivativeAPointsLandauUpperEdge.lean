/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauUpperEdge

open Complex MetaMathlibExt

-- No lower bound on the distance from the segment to nearby zeros is assumed.
example {f : ℂ → ℂ} {C : ℝ} (h : HasLandauDiskBounds f 2 0 1 400 C)
    (hf : ∀ z : ℂ, 400 ≤ z.im → AnalyticAt ℂ f z) :
    ∃ K : ℝ, ∀ V : ℝ, 400 ≤ V → (∀ z : ℂ, z.im = V → f z ≠ 0) →
      ‖∫ t : ℝ in (-1)..2, (2 : ℂ) ^ (t + V * I) * logDeriv f (t + V * I)‖ ≤ K * Real.log V := by
  obtain ⟨K, hK⟩ := h.exists_norm_top_integral_le (A := -1) (d := 4) (x := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K, fun V hv hn ↦ ?_⟩
  simpa using hK V hv (by linarith) (fun z _ _ e ↦ ⟨hf z (by linarith), hn z e⟩)
