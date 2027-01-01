/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ScottishBook90.Approximants

open Filter Topology LieGroup.IdentityChart
open scoped Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

example (r : ℕ → ℝ) : Approximates (fun _ => (⊥ : Subgroup G)) r (0 : E) :=
  Approximates.zero

example [LieGroup 𝓘(ℝ, E) ⊤ G] {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (a : E) :
    Approximates (fun n => Subgroup.closure {point G ((r n * r n) • a)}) r (-a) := by
  have ht : Tendsto (fun n => r n * r n / r n) atTop (𝓝 0) := by
    exact hr₀.congr' (Eventually.of_forall fun n => (mul_div_cancel_right₀ _ (hr n).ne').symm)
  rw [← neg_one_smul ℝ a]
  exact approximates_multiple (Eventually.of_forall fun _ => Subgroup.subset_closure (by simp))
    (fun n => mul_pos (hr n) (hr n)) hr hr₀ ht (-1)

example (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    (tangentCoord E G).symm (tangentCoord E G v) = v := by simp
