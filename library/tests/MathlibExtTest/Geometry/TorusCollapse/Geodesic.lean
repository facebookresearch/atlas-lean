/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Geodesic

/-! # The constant curve for a smooth metric on the real line -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (x : ℝ) : G.Geodesic (fun _ => x) := by
  refine ⟨contDiff_const, fun t _ => ?_⟩
  simpa using (hasDerivAt_const t (0 : ℝ))

end MathlibExt.Geometry.TorusCollapse
