/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.VariationIntegral

/-! # A constant variation and the derivative of an affine variation -/

namespace MathlibExt.Geometry.TorusCollapse

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : SmoothMetric V) (v : V) (s : ℝ) : G.energy (fun _ => v) s = 0 := by
  simp [SmoothMetric.energy, partialD]

example (s t : ℝ) :
    HasDerivAt (fun r => r + t) (partialD (1, 0) (fun z : ℝ × ℝ => z.1 + z.2) (s, t)) s :=
  hasDerivAt_left (X := fun z => z.1 + z.2) (by fun_prop) s t

end MathlibExt.Geometry.TorusCollapse
