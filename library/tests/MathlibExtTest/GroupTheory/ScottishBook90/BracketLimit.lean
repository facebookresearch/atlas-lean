/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ScottishBook90.BracketLimit

open Filter Topology LieGroup.IdentityChart
open scoped Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ⊤ G]

example (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0)) (v w : E) :
    Tendsto (fun n => (r n * r n)⁻¹ • quotient G
      (product G (r n • v, r n • w), product G (r n • w, r n • v))) atTop
      (𝓝 (mixed G v w - mixed G w v)) := by
  refine scaled_commutator G hr hr₀ (x := fun n => r n • v) (y := fun n => r n • w) ?_ ?_
  all_goals
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (inv_smul_smul₀ (hr n).ne' _).symm)
