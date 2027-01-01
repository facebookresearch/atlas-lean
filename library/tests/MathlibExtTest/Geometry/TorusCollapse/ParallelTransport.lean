/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.ParallelTransport

/-! # Parallel transport along a constant curve preserves squared length -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (x u : ℝ) :
    ∃ P : ℝ → ℝ, P 1 = u ∧ G.sq x (P 0) = G.sq x u := by
  obtain ⟨P, _, he, hp⟩ := G.parallel_terminal (X := fun _ => x) contDiff_const u
  refine ⟨P, he, ?_⟩
  rw [← he]
  exact hp.sq_eq contDiff_const ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

end MathlibExt.Geometry.TorusCollapse
