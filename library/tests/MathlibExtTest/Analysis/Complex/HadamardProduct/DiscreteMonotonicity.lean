/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.DiscreteMonotonicity

namespace MathlibExt.Analysis.Complex.HadamardProduct

example {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hi : Set.InjOn f (Metric.ball 0 R)) (hz : f 0 = 0) (hd : HasDerivAt f 1 0) :
    ‖Complex.wimanTaylorCoefficient (halfLog f 1) 1‖ ^ 2 ≤ 1 := by
  simpa [sub_nonpos] using logarithmic_inequality hR hf hi hz hd 1

end MathlibExt.Analysis.Complex.HadamardProduct
