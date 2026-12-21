/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Topology.FrontierProjection

/-! # Tests for projecting a frontier along connected fibers -/

open Set

-- Every vertical fiber through the half-plane crosses its boundary. Its frontier is noncompact.
private example : ¬ IsCompact (frontier ((univ : Set ℝ) ×ˢ Ici (0 : ℝ))) := by
  apply not_isCompact_frontier_of_fiberwise_crossing
  · rw [frontier_univ_prod_eq, frontier_Ici]
    exact ⟨(0, 0), mem_univ _, rfl⟩
  · intro p _
    constructor
    · refine ⟨1, ?_⟩
      simp [interior_prod_eq]
    · refine ⟨-1, ?_⟩
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) := isOpen_univ.prod isOpen_Iio
      apply interior_maximal (t := (univ : Set ℝ) ×ˢ Iio (0 : ℝ)) _ hopen
      · simp
      · rintro ⟨x, t⟩ ht hbad
        exact (not_le.mpr ht.2) hbad.2
