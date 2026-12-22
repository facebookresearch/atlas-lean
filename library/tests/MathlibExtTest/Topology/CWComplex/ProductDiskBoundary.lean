/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.ProductDiskBoundary
import Mathlib.Tactic

noncomputable section
open Set TopCat DiskFamily Topology

-- A zero-dimensional parameter has empty boundary; only the cell face contributes.
example (j : ℕ) : ∃ e : (disk.{0} 0 × disk.{0} j) ≃ₜ disk.{0} (0 + j),
    ∀ p, e p ∈ range (diskBoundaryInclusion (0 + j)) ↔ p.2 ∈ range (diskBoundaryInclusion j) := by
  obtain ⟨e, he⟩ := product_pair.{0} 0 j
  refine ⟨e, fun p ↦ (he p).trans (or_iff_right ?_)⟩
  rintro ⟨v, _⟩
  exact isEmptyElim (show Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 from v.down)

end
