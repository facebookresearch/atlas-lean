/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HankelMomentBound

open Metric MeasureTheory Real
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

example {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1) (m : ℕ) :
    π * r ^ (2 * (m + 1 + 2)) * ‖taylorCoeff f (m + 1)‖ ≤
      ∫ z in closedBall (0 : ℂ) r, ‖deriv f z‖ * ‖z‖ ^ m := by
  have hc := (hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hr')
  have hi : IntegrableOn (fun z => ‖deriv f z‖ * ‖z‖ ^ m) (closedBall (0 : ℂ) r) :=
    (hc.norm.mul (continuous_norm.continuousOn.pow m)).integrableOn_compact
      (isCompact_closedBall _ _)
  simpa using Complex.norm_det_taylor_le_of_majorant (k := 1) (m := m) (V := 1) hf hr hr' hi
    (fun t _ => by simp [Matrix.vandermonde_apply])
