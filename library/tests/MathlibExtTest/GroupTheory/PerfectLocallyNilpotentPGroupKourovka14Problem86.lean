/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PerfectLocallyNilpotentPGroupKourovka14Problem86
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.ZMod.Basic

/-! # Tests for the refutation of Kourovka Problem 14.86 -/

namespace MathlibExtTest.GroupTheory.PerfectLocallyNilpotentPGroupKourovka14Problem86

open MathlibExt.GroupTheory.PerfectLocallyNilpotentPGroupKourovka14Problem86Wanted

example : ¬ perfectLocallyNilpotentPGroupWithNilpotentProperSubgroups :=
  perfectLocallyNilpotentPGroupWithNilpotentProperSubgroups_refuted

-- Infiniteness cannot be dropped: the trivial group satisfies all the other conditions.
example : IsPGroup 2 Unit ∧ IsLocallyNilpotent Unit ∧ commutator Unit = ⊤ ∧
    ∀ H : Subgroup Unit, H ≠ ⊤ → Group.IsNilpotent H :=
  ⟨fun _ ↦ ⟨0, rfl⟩, fun _ _ ↦ inferInstance, Subsingleton.elim _ _, fun _ _ ↦ inferInstance⟩

-- Perfectness cannot be dropped: an infinite elementary abelian `2`-group satisfies all the other
-- conditions. The refutation then shows that it is not perfect.
example : ∃ (G : Type) (_ : Group G), Infinite G ∧ IsPGroup 2 G ∧ IsLocallyNilpotent G ∧
    commutator G ≠ ⊤ ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H := by
  have hp : IsPGroup 2 (Multiplicative (ℕ →₀ ZMod 2)) := fun x ↦ ⟨1, by
    rw [pow_one, pow_two]
    exact congrArg Multiplicative.ofAdd
      (Finsupp.ext fun i ↦ CharTwo.add_self_eq_zero (x.toAdd i))⟩
  exact ⟨Multiplicative (ℕ →₀ ZMod 2), inferInstance, inferInstance, hp, fun _ _ ↦ inferInstance,
    fun h ↦ perfectLocallyNilpotentPGroupWithNilpotentProperSubgroups_refuted
      ⟨2, Nat.prime_two, _, _, inferInstance, hp, fun _ _ ↦ inferInstance, h,
        fun _ _ ↦ inferInstance⟩,
    fun _ _ ↦ inferInstance⟩

end MathlibExtTest.GroupTheory.PerfectLocallyNilpotentPGroupKourovka14Problem86
