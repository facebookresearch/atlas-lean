/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GeneralizedTorsionRightOrderableKourovka16Problem48
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags

/-!
# Checks for generalized torsion and right orders

Extract a counterexample from the theorem and check that it has neither generalized torsion nor
right orders, and that it is nontrivial. Small groups test the two definitions: the integers have a
right order and no generalized torsion, and the permutations of the integers have generalized
torsion.
-/

namespace MathlibExtTest.GroupTheory.GeneralizedTorsionRightOrderableKourovka16Problem48

open MathlibExt.GroupTheory.GeneralizedTorsionRightOrderableKourovka16Problem48Wanted

/-- The theorem gives a nontrivial group without generalized torsion and without right orders. -/
example : ∃ (H : Type) (_ : Group H), Nontrivial H ∧ (∀ h : H, ¬ IsGeneralizedTorsion h) ∧
    rightOrders H = ∅ := by
  have h := noGeneralizedTorsionRightOrderable_refuted
  simp only [noGeneralizedTorsionRightOrderable, not_forall] at h
  obtain ⟨H, hH, h1, h2⟩ := h
  refine ⟨H, hH, ?_, h1, Set.not_nonempty_iff_eq_empty.mp h2⟩
  by_contra hn
  have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hn
  refine h2 ⟨fun _ _ => True, ⟨?_, fun _ _ _ _ => trivial⟩⟩
  exact { refl := fun _ => trivial, trans := fun _ _ _ _ _ => trivial,
          antisymm := fun _ _ _ _ => Subsingleton.elim _ _, total := fun _ _ => Or.inl trivial }

/-- The usual order of the integers is a right order. -/
example : (· ≤ ·) ∈ rightOrders (Multiplicative ℤ) :=
  ⟨inferInstance, fun _ _ c h => mul_le_mul_left h c⟩

/-- The integers have no generalized torsion. -/
example (a : Multiplicative ℤ) : ¬ IsGeneralizedTorsion a := by
  rintro ⟨ha, l, hl, hp⟩
  have hc (x : Multiplicative ℤ) : x⁻¹ * a * x = a := by simp [mul_comm]
  simp only [hc, List.map_const', List.prod_replicate] at hp
  have h := congrArg Multiplicative.toAdd hp
  have hmul : (l.length : ℤ) * a.toAdd = 0 := by simpa using h
  have hn : (l.length : ℤ) ≠ 0 := by simpa using hl
  exact ha (Multiplicative.toAdd.injective ((Int.mul_eq_zero.mp hmul).resolve_left hn))

/-- A translation of the integers is conjugate to its inverse by a reflection, so it is a
generalized torsion element of the group of permutations. -/
example : IsGeneralizedTorsion (Equiv.addRight (1 : ℤ)) := by
  refine ⟨fun h => ?_, [1, Equiv.neg ℤ], by simp, ?_⟩
  · simpa using Equiv.congr_fun h 0
  · ext x
    simp [Equiv.Perm.mul_apply]

/-- The identity is never a generalized torsion element. -/
example {H : Type*} [Group H] : ¬ IsGeneralizedTorsion (1 : H) := fun h => h.1 rfl

end MathlibExtTest.GroupTheory.GeneralizedTorsionRightOrderableKourovka16Problem48
