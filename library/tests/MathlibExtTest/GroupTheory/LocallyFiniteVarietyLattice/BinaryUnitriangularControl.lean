/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.BinaryUnitriangularControl

/-! Check the corner subgroup and the fourth power of a single Jordan block. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice


example (s : K) : Upper.corner s * Upper.corner s = 1 := by
  rw [← Upper.corner_add, CharTwo.add_self_eq_zero]
  rfl

example : (⟨fun _ => 1, 0, 0, 0, 0, 0, 0⟩ : Upper) ^ 4 = Upper.corner 1 := by
  rw [Upper.fourth_power]
  simp
