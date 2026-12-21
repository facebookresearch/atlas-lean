/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.NullspaceRegressionRisk

open InformationTheory MeasureTheory
open scoped ENNReal

-- A zero scalar design gives no coefficient information, even for a noise-free measurement.
example : (⨆ θ : ℝ, ∫⁻ _ : Unit, ENNReal.ofReal (‖(3 : ℝ) - θ‖ ^ 2)
    ∂Measure.dirac ()) = ⊤ := by
  simpa using nullspace_regression_risk (Measure.dirac ()) (0 : ℝ →ₗ[ℝ] ℝ) 1 one_ne_zero
    (by simp) (fun _ => 0) measurable_const (fun _ => 3) measurable_const
