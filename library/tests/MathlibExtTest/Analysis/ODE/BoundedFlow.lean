/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.BoundedFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A bounded nonlinear scalar field has complete trajectories -/

example (x : ℝ) : ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t, HasDerivAt y (Real.sin (y t)) t := by
  obtain ⟨φ, h0, hd, -⟩ := ODE.exists_global_flow_of_bounded
    (Real.contDiff_sin (n := 1)).locallyLipschitz (B := 1)
    (fun a ↦ by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one a)
  exact ⟨fun t ↦ φ t x, h0 x, hd x⟩
