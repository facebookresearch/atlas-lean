/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AntipodalGrid.GridCorrelations

open MathlibExt.GraphTheory.AntipodalGrid Finset

-- All signs can change without changing the large-coordinate set or goodness.
example {d : ℕ} {x : Point d} (hx : x ∈ good d) :
    flip univ x ∈ good d ∧ large (flip univ x) = large x ∧
      corr x (flip univ x) = -corr x x := by
  refine ⟨flip_mem _ hx, large_flip _ _, ?_⟩
  simp [corr, coord_flip]
