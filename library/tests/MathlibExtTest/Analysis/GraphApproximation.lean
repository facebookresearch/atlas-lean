/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.GraphApproximation

open MathlibExt.Analysis.SymmetricEnergy

open Filter Set
open scoped Topology RealInnerProductSpace

-- Test convergence on the span of a single nonzero vector.
example : ∃ B : ℕ → ℝ →L[ℝ] ℝ, Tendsto (fun j => ⟪B j 1, (1 : ℝ)⟫) atTop (𝓝 3) := by
  obtain ⟨B, _, _, h⟩ := symmetric_approximation (f := fun _ : Unit => (1 : ℝ))
    (g := fun _ => 3) (by simp)
  refine ⟨B, ?_⟩
  have hm : (1 : ℝ) ∈ (Submodule.span ℝ (range fun _ : Unit => (1 : ℝ))).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(), rfl⟩)
  simpa [Real.inner_apply] using h () 1 hm
