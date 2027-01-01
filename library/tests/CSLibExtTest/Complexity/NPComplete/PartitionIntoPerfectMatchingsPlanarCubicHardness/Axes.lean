/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Axes

/-! # Touching projection intervals allow endpoint contact -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing

example {p : ℝ × ℝ} (h₁ : p ∈ SimpleGraph.Segment (plot (-1, 1)) (plot (0, 0)))
    (h₂ : p ∈ SimpleGraph.Segment (plot (0, 0)) (plot (1, 1))) : p = plot (0, 0) := by
  have h : Apart (-1, 1) (0, 0) (0, 0) (1, 1) := ⟨(1, 0), by decide⟩
  obtain ⟨hp | hp, hq | hq⟩ := h.meet h₁ h₂
  · exact hq
  · have e : ((-1 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := congrArg Prod.fst (hp.symm.trans hq)
    have : (-1 : ℤ) = 1 := by exact_mod_cast e
    omega
  · exact hp
  · exact hp
