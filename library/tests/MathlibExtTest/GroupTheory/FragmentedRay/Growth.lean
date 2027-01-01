/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FragmentedRay.Growth

/-! # Tests for the layered ray counterexample -/

namespace MathlibExtTest.FragmentedRayGrowth
open FragmentedRay
open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

-- The missing even bond fixes its endpoint and is not a marker.
example : 0 ∉ marked ∧ move 1 0 = 0 ∧ move 0 0 = 1 := by
  have a := move_eq 1 0
  have b := move_eq 0 0
  simp [advance, bond, dye, enabled, marked] at a b ⊢
  omega

-- The first marked seam has a site on each side.
example : 15 ∈ marked ∧ 16 ∈ marked := by
  have e : dye 16 = some 0 := by simpa using dye_odd 4 1 (by decide)
  change dye (bond 15) = some 0 ∧ dye (bond 16) = some 0
  exact ⟨e, e⟩

-- An arrival is recorded at time three, without reading the next letter at that seam.
example (p : ℕ → Point) (a : p 0 = (0, 0)) (b : p 1 = (1, 0)) (c : p 2 = (2, 0))
    (d : p 3 = (3, 0)) : stop p 0 (-4) 3 0 4 = 3 := by
  obtain ⟨_, h, e, before⟩ := stop_spec p 0 (-4) 3 (Nat.zero_le 4)
  generalize stop p 0 (-4) 3 0 4 = t at *
  have le : t ≤ 3 := by
    by_contra! ht
    have := before 3 (by decide) ht
    simp [d] at this
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [a, b, c] at e ⊢

-- Distinct assignments on four sites already force sixteen different elements.
example : 16 ≤ family.growth (322 * 4 ^ 4) := growth_lower 2

-- The conclusion concerns one group satisfying both growth conditions simultaneously.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsJustInfinite G ∧
    HasIntermediateGrowth G ∧ ¬ IsBranchGroup G := by
  by_contra! h
  exact justInfiniteIntermediateGrowthIsBranch_refuted fun G _ hfg hj hg => h G _ hfg hj hg

end MathlibExtTest.FragmentedRayGrowth
