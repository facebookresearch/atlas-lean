/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DiskKernelEstimate

open Real MeasureTheory Metric
open scoped ComplexConjugate

example {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G (closedBall 0 1)) (h0 : G 0 = 0)
    {v : ℂ} (hv : ‖v‖ < 1) :
    (G v).re ≤ -Real.log ‖1 - conj v * v‖ +
      ((∫ z in closedBall (0 : ℂ) 1, ‖deriv G z‖ ^ 2) / π) / 4 := by
  simpa [h0] using Complex.sum_re_le_dirichlet_energy hg h0 (fun _ : Unit => v)
    (fun _ => hv) (w := 0) (by simp) (p := 1) zero_lt_one
