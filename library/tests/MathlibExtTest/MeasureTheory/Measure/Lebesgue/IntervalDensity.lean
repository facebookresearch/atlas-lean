/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.IntervalDensity

open Set MeasureTheory

-- The closed interval's boundary has half density, not full density.
example : Real.HasIntervalDensity (Icc 0 1) 0 (1 / 2) := by
  simpa using Real.hasIntervalDensity_Icc (show (0 : ℝ) < 1 by norm_num) 0

example : Real.HasIntervalDensity (Icc 0 1) 2 0 := by
  simpa [mem_Ioo] using Real.hasIntervalDensity_Icc (show (0 : ℝ) < 1 by norm_num) 2

-- The indicator conclusion splits into the two usual almost-everywhere statements.
example {E : Set ℝ} (h : NullMeasurableSet E volume) :
    ∀ᵐ x, (x ∈ E → Real.HasIntervalDensity E x 1) ∧ (x ∉ E → Real.HasIntervalDensity E x 0) := by
  filter_upwards [Real.ae_hasIntervalDensity_indicator h] with x hx
  exact ⟨fun h ↦ by simpa [h] using hx, fun h ↦ by simpa [h] using hx⟩
