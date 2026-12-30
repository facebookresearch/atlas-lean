/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeFiveInvolutionsKourovka19Problem36

/-!
# Consequences of the classification of groups with {3, 5}-involutions
-/

open MathlibExt.GroupTheory.ThreeFiveInvolutionsKourovka19Problem36Wanted

/-- A transposition is an involution. -/
example : IsInvolution (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The identity is not an involution. -/
example {G : Type*} [Group G] : ¬ IsInvolution (1 : G) := fun h => h.2 rfl

/-- The classification applies to a group that satisfies the hypotheses of the problem, and shows
that the group is finite. -/
example {G : Type} [Group G] (hG : IsMulTorsion G)
    (hgen : Subgroup.closure {x : G | IsInvolution x} = ⊤)
    (hord : ∀ x y : G, IsInvolution x → IsInvolution y →
      orderOf (x * y) = 1 ∨ orderOf (x * y) = 2 ∨ orderOf (x * y) = 3 ∨ orderOf (x * y) = 5)
    (h1 : ∃ x : G, IsInvolution x)
    (h2 : ∃ x y : G, IsInvolution x ∧ IsInvolution y ∧ orderOf (x * y) = 2)
    (h3 : ∃ x y : G, IsInvolution x ∧ IsInvolution y ∧ orderOf (x * y) = 3)
    (h5 : ∃ x y : G, IsInvolution x ∧ IsInvolution y ∧ orderOf (x * y) = 5) :
    Finite G := by
  have h := threeFiveInvolutionsClassification_holds G hG hgen (by simpa using hord) (by
    rintro d (rfl | rfl | rfl | rfl)
    · obtain ⟨x, hx⟩ := h1
      exact ⟨x, x, hx, hx, by rw [← sq, hx.1, orderOf_one]⟩
    · exact h2
    · exact h3
    · exact h5)
  have : Finite (GaloisField 2 4) := inferInstance
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Finite.of_equiv _ e.symm.toEquiv
  · exact Finite.of_equiv _ e.symm.toEquiv
