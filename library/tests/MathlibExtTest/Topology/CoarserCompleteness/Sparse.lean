/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CoarserCompleteness.Sparse

/-! On a discrete group the covering condition forces a finite multiple. -/

open Set Topology CoarserCompleteness
open scoped Pointwise

example {G : Type*} [AddCommGroup G] [τ : TopologicalSpace G] [DiscreteTopology G]
    (h : ∀ (σ : TopologicalSpace G) (hg : @IsTopologicalAddGroup G σ _), τ ≤ σ →
      @T2Space G σ → @CompleteSpace G (@IsTopologicalAddGroup.rightUniformSpace G _ σ hg)) :
    ∃ n : ℕ, 0 < n ∧ (range fun x : G => (n : ℤ) • x).Finite := by
  obtain ⟨n, hn, F, hf, hF⟩ := covered_multiple h {0} (by simp)
  exact ⟨n, hn, (hf.add (finite_singleton _)).subset hF⟩
