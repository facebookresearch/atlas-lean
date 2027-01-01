/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ScottishBook90.LocalProduct

open Filter Topology LieGroup.IdentityChart
open scoped Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

example : product G (0 : E × E) = 0 := by simp [product]

example (x : E) : quotient G (x, x) = 0 := by simp [quotient]

example : ∀ᶠ x : E in 𝓝 0, product G (x, 0) = x := by
  simpa [product] using coord_point E G

example [LieGroup 𝓘(ℝ, E) ⊤ G] (v w : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ⁅v, w⁆ = (mixed (E := E) G v w - mixed (E := E) G w v : E) := bracket_eq_mixed v w
