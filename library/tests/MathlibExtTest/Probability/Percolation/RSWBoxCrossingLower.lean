/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Percolation.RSWBoxCrossingLower

/-!
# Tests for the critical box-crossing lower bound
-/

namespace MathlibExtTest.Probability.Percolation.RSWBoxCrossingLower

open MathlibExt.Probability.Percolation.RSWCriticalBondWanted
open StatMech.RSW.Box

-- A single constant works at every even height, including height zero.
example : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ,
    c ≤ criticalBondMeasure.real (horizontalCrossingEvent 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
  obtain ⟨c, hc, h⟩ := rsw_box_crossing_lower (3 / 2) (by norm_num)
  refine ⟨c, hc, fun m => ?_⟩
  have hw : (3 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = ((3 * (m : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  have hbox := h (2 * m)
  rw [boxCrossingEvent, hw, Int.floor_intCast, Int.toNat_of_nonneg (by positivity :
    (0 : ℤ) ≤ 3 * m)] at hbox
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbox

-- At a subunit aspect ratio the first positive height can have zero width.
example : criticalBondMeasure.real (boxCrossingEvent (1 / 2) 1) = 1 := by
  have h : boxCrossingEvent (1 / 2) 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    have hw : ⌊(1 / 2 : ℝ) * (1 : ℕ)⌋ = 0 := by norm_num
    rw [boxCrossingEvent, hw]
    change HorizontalCrossing ω 0 0 0 1
    have hz : (0 : StatMech.Lattice.Site 2) ∈ rect 0 0 0 1 := by simp [mem_rect]
    exact ⟨⟨0, hz, rfl⟩, ⟨0, hz, rfl⟩, SimpleGraph.Reachable.refl _⟩
  rw [h, MeasureTheory.probReal_univ]

end MathlibExtTest.Probability.Percolation.RSWBoxCrossingLower
