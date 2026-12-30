/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.EndomorphismPartialIsomorphismCountKourovka19Problem20
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace MathlibExtTest.GroupTheory.EndomorphismPartialIsomorphismCountKourovka19Problem20

open MathlibExt.GroupTheory.EndomorphismPartialIsomorphismCountKourovka19Problem20Wanted

-- Some finite non-abelian group has as many endomorphisms as partial isomorphisms.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G), (∃ x y : G, x * y ≠ y * x) ∧
    Nat.card (G →* G) = Nat.card (Σ H : Subgroup G, Σ K : Subgroup G, (H ≃* K)) := by
  have h := endPartialIsoCountImpliesAbelian_refuted
  simp only [endPartialIsoCountImpliesAbelian, not_forall] at h
  obtain ⟨G, _, _, h1, x, y, h2⟩ := h
  exact ⟨G, inferInstance, inferInstance, ⟨x, y, h2⟩, h1⟩

-- The isomorphism between trivial subgroups counts once and there is no empty partial isomorphism:
-- both numbers are `1` for the trivial group.
example : Nat.card (Unit →* Unit) = 1 ∧
    Nat.card (Σ H : Subgroup Unit, Σ K : Subgroup Unit, (H ≃* K)) = 1 := by
  refine ⟨by simp, Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟨⊤, ⊤, MulEquiv.refl _⟩⟩⟩⟩
  rintro ⟨H, K, f⟩ ⟨H', K', f'⟩
  obtain rfl := Subsingleton.elim H H'
  obtain rfl := Subsingleton.elim K K'
  rw [show f = f' from MulEquiv.ext fun x ↦ Subsingleton.elim _ _]

-- Both numbers are `2` for the group of order two.
example : Nat.card (Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) = 2 ∧
    Nat.card (Σ H : Subgroup (Multiplicative (ZMod 2)), Σ K : Subgroup (Multiplicative (ZMod 2)),
      (H ≃* K)) = 2 := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  have : Fact (Nat.card (Multiplicative (ZMod 2))).Prime := ⟨by rw [hcard]; exact Nat.prime_two⟩
  have hfix : ∀ y z : Multiplicative (ZMod 2), (y = 1 ↔ z = 1) → y = z := by decide
  constructor
  · refine Nat.card_eq_two_iff.2 ⟨1, MonoidHom.id _, fun h ↦ ?_, Set.eq_univ_of_forall fun f ↦ ?_⟩
    · exact absurd (DFunLike.congr_fun h (.ofAdd 1)) (by decide)
    · by_cases h : f (.ofAdd 1) = 1
      · refine Or.inl (MonoidHom.ext fun x ↦ ?_)
        obtain rfl | rfl : x = 1 ∨ x = .ofAdd 1 := by revert x; decide
        · exact map_one f
        · exact h
      · refine Or.inr (MonoidHom.ext fun x ↦ hfix _ _ ?_)
        obtain rfl | rfl : x = 1 ∨ x = .ofAdd 1 := by revert x; decide
        · simp
        · exact iff_of_false h (by decide)
  · refine Nat.card_eq_two_iff.2 ⟨⟨⊥, ⊥, .refl _⟩, ⟨⊤, ⊤, .refl _⟩,
      fun h ↦ bot_ne_top (congrArg Sigma.fst h), Set.eq_univ_of_forall ?_⟩
    rintro ⟨H, K, f⟩
    have hf : ∀ x : H, (f x : Multiplicative (ZMod 2)) = x := fun x ↦ hfix _ _ (by simp)
    obtain rfl : H = K := by
      refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [show x = f ⟨x, hx⟩ from (hf ⟨x, hx⟩).symm]; exact (f ⟨x, hx⟩).2
      · rw [show x = f.symm ⟨x, hx⟩ by rw [← hf, f.apply_symm_apply]]; exact (f.symm ⟨x, hx⟩).2
    obtain rfl : f = .refl H := MulEquiv.ext fun x ↦ Subtype.ext (hf x)
    rcases H.eq_bot_or_eq_top_of_prime_card with rfl | rfl <;> simp

end MathlibExtTest.GroupTheory.EndomorphismPartialIsomorphismCountKourovka19Problem20
