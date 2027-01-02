/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.ExponentialCoefficients

namespace MathlibExt.Analysis.Complex.HadamardProduct

example {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hi : Set.InjOn f (Metric.ball 0 R)) (hz : f 0 = 0) (hd : HasDerivAt f 1 0) :
    ∃ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 ∧ Complex.wimanTaylorCoefficient f 2 = 2 * x * y := by
  obtain ⟨c, h, he⟩ := exists_factor hR hf hi hz hd
  refine ⟨c 0, c 1, ?_, ?_⟩
  · simpa [Finset.sum_range_succ, show (1 : ℝ) + 1 = 2 by norm_num] using h 1
  · rw [he 1]
    simp [Finset.sum_range_succ]
    ring

end MathlibExt.Analysis.Complex.HadamardProduct
