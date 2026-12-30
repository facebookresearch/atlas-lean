/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauLeft

open Complex MetaMathlibExt

-- The starting height can be taken at the threshold for the first disk.
example {f : ℂ → ℂ} {C : ℝ} (h : HasLandauDiskBounds f 2 0 1 400 C) (hC : 0 < C)
    (hf : ∀ z : ℂ, z.re ≤ -1 → 400 ≤ z.im → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (he : Real.exp 1 ≤ 400) :
    ∃ K : ℝ, ∀ V : ℝ, 400 ≤ V →
      ‖∫ t in (400 : ℝ)..V, (2 : ℂ) ^ (-1 + t * I) * logDeriv f (-1 + t * I)‖ ≤
        K * Real.log V := by
  simpa using h.exists_norm_left_integral_le (d := 4) (x := 2) hC (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl he hf
