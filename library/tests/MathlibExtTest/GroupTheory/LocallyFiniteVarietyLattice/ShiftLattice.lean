/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ShiftLattice

/-! Test that the four restrictions generate an infinite lattice of laws. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

example : ∃ A B D S : AddSubgroup Signals,
    (latticeClosure ({laws A, laws B, laws D, laws S} : Set (Subgroup Word))).Infinite := by
  obtain ⟨A, B, D, S, f, hi, hf⟩ := shift_sequence
  exact ⟨A, B, D, S, (Set.infinite_range_of_injective hi).mono (Set.range_subset_iff.mpr hf)⟩
