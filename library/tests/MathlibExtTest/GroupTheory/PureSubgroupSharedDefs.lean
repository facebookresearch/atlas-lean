/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.PureSubgroupSharedDefs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace MathlibExt.GroupTheory.PureSubgroupShared

/-- The whole group is a pure subgroup of itself. -/
example {A : Type} [AddCommGroup A] : IsPureSubgroup (⊤ : AddSubgroup A) :=
  fun _ a _ => ⟨a, AddSubgroup.mem_top a, rfl⟩

/-- The trivial subgroup is pure. -/
example {A : Type} [AddCommGroup A] : IsPureSubgroup (⊥ : AddSubgroup A) := by
  intro n a h
  exact ⟨0, AddSubgroup.zero_mem _, by rw [AddSubgroup.mem_bot.mp h, zsmul_zero]⟩

/-- The even integers are not pure in `ℤ`: `2 • 1` is even, but no even `b` has `2 • b = 2`. -/
example : ¬ IsPureSubgroup (AddSubgroup.zmultiples (2 : ℤ)) := by
  intro h
  obtain ⟨b, hb, hbe⟩ := h 2 1 (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, rfl⟩)
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  simp only [smul_eq_mul] at hbe
  omega

end MathlibExt.GroupTheory.PureSubgroupShared
