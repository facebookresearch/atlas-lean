/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DiskMeanGrowth

open Real Metric

example {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) (c : ℂ) :
    circleAverage (fun _ => ‖c‖ ^ 2) 0 R ≤ ‖c‖ ^ 2 := by
  simpa only [neg_zero, rpow_zero, one_mul] using Complex.circleAverage_norm_sq_le_of_deriv
    (F := fun _ => c) (differentiableOn_const c) (b := 0) le_rfl (by simp) hR hR'
