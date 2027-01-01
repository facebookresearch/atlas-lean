/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.ConformalRadius

namespace MathlibExt.Analysis.Complex.HadamardProduct

-- Start with the identity and factor it through the map with derivative two.
example : ∃ F w : ℂ → ℂ, DiskMap F 2 ∧ HasDerivAt w ((1 / 2 : ℝ) : ℂ) 0 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, F (w z) = z := by
  have h : (1 : ℝ) < 2 := by norm_num
  obtain ⟨G, hg, hG, hsub⟩ := exists_nested_maps h (f := id) differentiableOn_id
    (Set.injOn_id _) rfl (hasDerivAt_id _)
  have h1 := hG 1 le_rfl
  have h2 := hG 2 h.le
  obtain ⟨w, -, -, -, hd, hw⟩ :=
    h2.transition h1.holo h1.zero h1.deriv (hsub 1 2 le_rfl h.le)
  exact ⟨_, w, h2, hd, by simpa [hg] using hw⟩

end MathlibExt.Analysis.Complex.HadamardProduct
