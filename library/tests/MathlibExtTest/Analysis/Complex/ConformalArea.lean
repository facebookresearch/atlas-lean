/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ConformalArea

open Set Metric MeasureTheory Real

example {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in {z : ℂ | ‖z‖ ∈ Ioc a b}, ‖z⁻¹‖ ^ 2 ≤ 2 * π * Real.log (b / a) := by
  have hm : MeasurableSet {z : ℂ | ‖z‖ ∈ Ioc a b} :=
    measurableSet_Ioc.preimage (continuous_norm (E := ℂ)).measurable
  simpa using Complex.integral_norm_logDeriv_sq_le (f := id) hm
    (fun _ _ => differentiableAt_id) (injOn_id _) ha hab (fun _ hz => hz)
