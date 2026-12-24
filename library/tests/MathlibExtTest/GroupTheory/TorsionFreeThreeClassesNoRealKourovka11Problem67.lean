/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TorsionFreeThreeClassesNoRealKourovka11Problem67

/-!
# Tests for Kourovka Problem 11.67
-/

open MathlibExt.GroupTheory.TorsionFreeThreeClassesNoRealKourovka11Problem67Wanted

/-- The proof supplies exactly the three clauses of the original problem. -/
example : ∃ (G : Type) (_ : Group G), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    Nat.card (ConjClasses G) = 3 ∧ ∀ g : G, g ≠ 1 → ¬ IsConj g g⁻¹ :=
  torsionFreeThreeClassesNoInverseConj_holds

/-- In the resulting group `x * y⁻¹` and `y * x⁻¹` cannot be conjugate for distinct `x, y`,
since they are inverses. -/
example : ∃ (G : Type) (_ : Group G), Nat.card (ConjClasses G) = 3 ∧
    ∀ x y : G, IsConj (x * y⁻¹) (y * x⁻¹) → x = y := by
  obtain ⟨G, _, _, hc, hn⟩ := torsionFreeThreeClassesNoInverseConj_holds
  refine ⟨G, inferInstance, hc, fun x y h ↦ ?_⟩
  by_contra hxy
  exact hn (x * y⁻¹) (mt mul_inv_eq_one.mp hxy) (by simpa using h)
