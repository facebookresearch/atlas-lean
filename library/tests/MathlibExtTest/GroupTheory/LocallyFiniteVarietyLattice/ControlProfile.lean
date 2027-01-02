/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ControlProfile

/-! Every profile group is finite and has nontrivial central tags for positive size. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice


example (n : ℕ) : Finite (Profile n) := by infer_instance

example (n : ℕ) (i : Fin n) : Profile.cell (tag i) ≠ 1 := by
  rw [← Profile.cell_zero]
  exact fun he => tag_ne_zero i (Profile.cell_injective he)

example (x : Profile 1) (t : Label (Space 1)) :
    Profile.cell t * (x * Profile.cell t) = x := by
  rw [← mul_assoc, (Profile.cell_commute t x).eq, mul_assoc, Profile.cell_sq, mul_one]
