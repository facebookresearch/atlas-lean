/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Kourovka15Problem42

/-! # Tests for the failure of the Ore condition in the group algebra of Thompson's group -/

namespace MathlibExtTest.GroupTheory.Kourovka15Problem42

open MathlibExt.GroupTheory.Kourovka15Problem42Wanted
open CannonFloydParry (ThompsonGroupF)

/-- Every nontrivial commutative semiring satisfies the Ore condition, because `a * b = b * a`. -/
private theorem satisfiesOreCondition_of_comm (R : Type*) [CommSemiring R] [Nontrivial R] :
    SatisfiesOreCondition R := by
  intro a b
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1, 1, by rw [h.1, h.2], Or.inl one_ne_zero⟩
  · exact ⟨b, a, mul_comm a b, by tauto⟩

-- The condition holds for the group algebra of an infinite cyclic group, so the theorem depends on
-- the group.
example : SatisfiesOreCondition (MonoidAlgebra ℚ (Multiplicative ℤ)) :=
  satisfiesOreCondition_of_comm _

-- Over some field there are two elements of the group algebra whose only common right multiple is
-- the trivial one. Both are nonzero, and neither is a right multiple of the other.
example : ∃ (k : Type) (_ : Field k) (a b : MonoidAlgebra k ThompsonGroupF),
    (∀ u v, a * u = b * v → u = 0 ∧ v = 0) ∧ a ≠ 0 ∧ b ≠ 0 ∧ (∀ v, a ≠ b * v) ∧ ∀ u, b ≠ a * u := by
  obtain ⟨k, _, a, b, h⟩ : ∃ (k : Type) (_ : Field k) (a b : MonoidAlgebra k ThompsonGroupF),
      ∀ u v, a * u = b * v → u = 0 ∧ v = 0 := by
    by_contra! hcon
    refine conjecture_refuted fun k _ a b => ?_
    obtain ⟨u, v, huv, hne⟩ := hcon k ‹_› a b
    exact ⟨u, v, huv, or_iff_not_imp_left.mpr fun hu => hne (not_not.mp hu)⟩
  refine ⟨k, ‹_›, a, b, h, ?_, ?_, fun v hv => ?_, fun u hu => ?_⟩
  · rintro rfl
    exact one_ne_zero (h 1 0 (by simp)).1
  · rintro rfl
    exact one_ne_zero (h 0 1 (by simp)).2
  · exact one_ne_zero (h 1 v (by rw [mul_one, hv])).1
  · exact one_ne_zero (h u 1 (by rw [mul_one, hu])).2

-- Thompson's group is not commutative: otherwise its group algebras would satisfy the condition.
example : ∃ g h : ThompsonGroupF, g * h ≠ h * g := by
  by_contra! hcomm
  refine conjecture_refuted fun k _ => ?_
  let _ : CommGroup ThompsonGroupF := { (inferInstance : Group ThompsonGroupF) with
    mul_comm := hcomm }
  exact satisfiesOreCondition_of_comm (MonoidAlgebra k ThompsonGroupF)

end MathlibExtTest.GroupTheory.Kourovka15Problem42
