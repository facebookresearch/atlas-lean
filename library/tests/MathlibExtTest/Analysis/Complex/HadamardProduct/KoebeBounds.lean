/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.KoebeBounds

namespace MathlibExt.Analysis.Complex.HadamardProduct

example {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp (2 * halfLog id 1 z) = 1 := by
  have h : DiskMap id 1 := ⟨differentiableOn_id, Set.injOn_id _, rfl, zero_lt_one,
    by simpa using (hasDerivAt_id (𝕜 := ℂ) (0 : ℂ))⟩
  rw [h.exp_halfLog hz]
  by_cases hn : z = 0
  · simp [hn, dslope_same]
  · simp [dslope_of_ne _ hn, slope_def_field, hn]

end MathlibExt.Analysis.Complex.HadamardProduct
