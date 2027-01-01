/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Poisson

/-! # Nonnegativity and upper bound on the kernel -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example {c w ζ : ℂ} (hw : ‖w - c‖ ≤ 1) (hζ : ζ ∈ Metric.sphere c 2) :
    poissonKernel c w ζ ∈ Set.Icc (0 : ℝ) 4 :=
  ⟨poissonKernel_nonneg hζ (mem_ball_iff_norm.mpr (hw.trans_lt (by norm_num : (1 : ℝ) < 2))),
    kernel_bound hw hζ⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
