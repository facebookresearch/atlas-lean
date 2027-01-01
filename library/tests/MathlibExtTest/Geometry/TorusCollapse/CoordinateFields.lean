/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.CoordinateFields

/-! # Commuting constant directions on the real line -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (a b x : ℝ) :
    G.connection (fun _ => a) (G.connection (fun _ => b) id) x -
      G.connection (fun _ => b) (G.connection (fun _ => a) id) x =
      G.curvature x a b x := by
  have h := G.connection_commutator (A := fun _ => a) (B := fun _ => b) (x := x)
    contDiffAt_const contDiffAt_const contDiffAt_id
  simpa [SmoothMetric.connection] using h

end MathlibExt.Geometry.TorusCollapse
