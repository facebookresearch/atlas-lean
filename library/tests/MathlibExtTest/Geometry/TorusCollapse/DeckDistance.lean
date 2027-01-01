/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.DeckDistance

/-! # Displacement under opposite translations for a periodic metric -/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

example {G : SmoothMetric (EuclideanSpace ℝ (Fin 2))} (hp : G.Periodic)
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ) :
    G.distance x (x + shift (-k)) = G.distance x (x + shift k) := by
  obtain ⟨B, h⟩ := hp.bounds
  simpa [h.symm (x + shift k) x] using (hp.translate x (x + shift (-k)) k).symm

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
