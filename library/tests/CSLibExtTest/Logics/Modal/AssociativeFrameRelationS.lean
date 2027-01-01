/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.AssociativeFrameRelationS

namespace AssociativeFrameRelationSTest

open AssociativeModalLogic AssociativeModalLogic.Frame

/-- In the union frame on the subsets of `ℕ`, where `R X Y Z` means `X = Y ∪ Z`, the relation S
is reverse inclusion: `X S Y` holds exactly when `Y ⊆ X`. -/
example (A B : Set ℕ) : relS (Frame.ofRelation fun X Y Z : Set ℕ ↦ X = Y ∪ Z) A B ↔ B ⊆ A := by
  constructor
  · rintro ⟨a, b, h | h | ⟨z, hz, hz'⟩⟩
    · change A = a ∪ B at h
      exact h ▸ Set.subset_union_right
    · change A = B ∪ a at h
      exact h ▸ Set.subset_union_left
    · change A = z ∪ b at hz
      change z = a ∪ B at hz'
      exact hz ▸ hz' ▸ Set.subset_union_right.trans Set.subset_union_left
  · intro h
    exact ⟨A, A, Or.inl (show A = A ∪ B from (Set.union_eq_left.mpr h).symm)⟩

/-- In the frame of the multiplicative semigroup `ℕ`, where `R x y z` means `x = y * z`, the
relation S is reverse divisibility: `x S y` holds exactly when `y ∣ x`. -/
example (x y : ℕ) : relS (ofSemigroup ℕ) x y ↔ y ∣ x := by
  constructor
  · rintro ⟨a, b, h | h | ⟨z, hz, hz'⟩⟩
    · change x = a * y at h
      exact ⟨a, h.trans (Nat.mul_comm a y)⟩
    · change x = y * a at h
      exact ⟨a, h⟩
    · change x = z * b at hz
      change z = a * y at hz'
      exact ⟨a * b, by rw [hz, hz', Nat.mul_comm a y, Nat.mul_assoc]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, y * c, Or.inr (Or.inl rfl)⟩

/-- In a frame whose ternary relation is empty, the relation S is empty. -/
example (x y : Unit) : ¬ relS (Frame.ofRelation fun _ _ _ : Unit ↦ False) x y := by
  rintro ⟨a, b, h | h | ⟨z, hz, -⟩⟩
  · exact h
  · exact h
  · exact hz

end AssociativeFrameRelationSTest
