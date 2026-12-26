/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Layers

/-! # The 81-level bound under the spacing and residue hypotheses in dimension one -/

namespace MathlibExt.Geometry.TorusCollapse.Axis

example {l ε r : ℝ} (A : Axis 1 l ε) (hr : 0 < r) (hl : 81 * r ≤ l)
    (hR : 4 * 81 * r ≤ 1 / (100 * 81))
    (hu : ∀ t ∈ Set.Icc 0 l, ∀ v : Fin 1 → ZMod 3, ∃ k, reduce k = v ∧ A.displacement t k ≤ r) :
    False := by
  have h := A.layers (m := 81) (a := 4) (by decide) hr
    (by simpa using hl) (by simpa using hR) hu
  exact (by decide : ¬ 81 ≤ 32 ^ 1) h

end MathlibExt.Geometry.TorusCollapse.Axis
