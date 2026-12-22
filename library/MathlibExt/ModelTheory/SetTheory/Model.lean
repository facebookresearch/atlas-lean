/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.SetTheory.Semantics

/-!
# Arbitrary models of full ZFC

The membership interface retains every finite ZFC axiom and all parameterized
instances of full separation and replacement. It is equivalent to being a
model of the first-order theory `zfc`; no transitivity or external
well-foundedness is assumed of the underlying type or relation.
-/

@[expose] public section

namespace FirstOrder.SetTheory

universe u

/-- The membership properties of an arbitrary model of the full first-order ZFC theory. -/
structure ZFCModel (M : Type u) [language.Structure M] : Prop where
  /-- Sets with the same members are equal. -/
  extensionality : ∀ x y : M, (∀ z : M, Membership z x ↔ Membership z y) → x = y
  /-- A set with no members exists. -/
  emptySet : ∃ x : M, ∀ y : M, ¬ Membership y x
  /-- Unordered pairs exist. -/
  pairing : ∀ x y : M, ∃ p : M, ∀ z : M, Membership z p ↔ z = x ∨ z = y
  /-- Unions exist. -/
  union : ∀ x : M, ∃ s : M, ∀ z : M,
    Membership z s ↔ ∃ y : M, Membership y x ∧ Membership z y
  /-- Power sets represent all internally included sets. -/
  powerSet : ∀ x : M, ∃ p : M, ∀ s : M,
    Membership s p ↔ ∀ z : M, Membership z s → Membership z x
  /-- An inductive set containing an empty set exists. -/
  infinity : ∃ I e : M, ((∀ z : M, ¬ Membership z e) ∧ Membership e I) ∧
    ∀ x : M, Membership x I → ∃ s : M, Membership s I ∧
      ∀ z : M, Membership z s ↔ Membership z x ∨ z = x
  /-- Internal regularity holds for every internally nonempty set. -/
  foundation : ∀ x : M, (∃ y : M, Membership y x) →
    ∃ y : M, Membership y x ∧ ∀ z : M, Membership z y → ¬ Membership z x
  /-- A set of Kuratowski pairs codes a choice function on every family of nonempty sets. -/
  choice : ∀ a : M, (∀ x : M, Membership x a → ∃ y : M, Membership y x) →
    ∃ c : M, (∀ x : M, Membership x a → ∃ y : M,
      (Membership y x ∧ ∃ p : M, IsOrderedPair x y p ∧ Membership p c) ∧
        ∀ z : M, (Membership z x ∧ ∃ p : M, IsOrderedPair x z p ∧ Membership p c) → z = y) ∧
      ∀ p : M, Membership p c → ∃ x y : M,
        (Membership x a ∧ Membership y x) ∧ IsOrderedPair x y p
  /-- Full separation holds for every formula and every finite parameter tuple. -/
  separation : ∀ (n : ℕ) (φ : language.Formula (Fin (n + 1))) (params : Fin n → M) (a : M),
    ∃ b : M, ∀ x : M, Membership x b ↔ Membership x a ∧ φ.Realize (Fin.lastCases x params)
  /-- Full replacement holds for every formula and every finite parameter tuple. -/
  replacement : ∀ (n : ℕ) (φ : language.Formula (Fin (n + 2))) (params : Fin n → M) (a : M),
    (∀ x : M, Membership x a → ∃! y : M,
      φ.Realize (Fin.lastCases y (Fin.lastCases x params))) →
    ∃ b : M, ∀ y : M, Membership y b ↔ ∃ x : M, Membership x a ∧
      φ.Realize (Fin.lastCases y (Fin.lastCases x params))

variable {M : Type u} [language.Structure M]

/-- The membership interface satisfies every sentence of the full ZFC theory. -/
theorem ZFCModel.axioms (h : ZFCModel M) : M ⊨ zfc := by
  constructor
  intro ψ hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨n, φ, rfl⟩ | ⟨n, φ, rfl⟩
  · exact realize_extensionality.mpr h.extensionality
  · exact realize_emptySet.mpr h.emptySet
  · exact realize_pairing.mpr h.pairing
  · exact realize_union.mpr h.union
  · exact realize_powerSet.mpr h.powerSet
  · exact realize_infinity.mpr h.infinity
  · exact realize_foundation.mpr h.foundation
  · exact realize_choice.mpr h.choice
  · exact (realize_separation n φ).mpr (h.separation n φ)
  · exact (realize_replacement n φ).mpr (h.replacement n φ)

/-- The membership interface is exactly satisfaction of the fixed first-order ZFC theory. -/
theorem zfcModel_iff : ZFCModel M ↔ M ⊨ zfc := by
  constructor
  · exact ZFCModel.axioms
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact realize_extensionality.mp (h.realize_of_mem _ (by simp [zfc]))
    · exact realize_emptySet.mp (h.realize_of_mem _ (by simp [zfc]))
    · exact realize_pairing.mp (h.realize_of_mem _ (by simp [zfc]))
    · exact realize_union.mp (h.realize_of_mem _ (by simp [zfc]))
    · exact realize_powerSet.mp (h.realize_of_mem _ (by simp [zfc]))
    · exact realize_infinity.mp (h.realize_of_mem _ (by simp [zfc]))
    · exact realize_foundation.mp (h.realize_of_mem _ (by simp [zfc]))
    · exact realize_choice.mp (h.realize_of_mem _ (by simp [zfc]))
    · intro n φ
      apply (realize_separation n φ).mp
      apply h.realize_of_mem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨n, φ, rfl⟩))))))))
    · intro n φ
      apply (realize_replacement n φ).mp
      apply h.realize_of_mem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨n, φ, rfl⟩))))))))

/-- The empty-set axiom already ensures the model universe is nonempty. -/
theorem ZFCModel.nonempty (h : ZFCModel M) : Nonempty M :=
  ⟨h.emptySet.choose⟩

/-- Internal regularity and pairing rule out a self-member, without external induction. -/
theorem ZFCModel.not_mem_self (h : ZFCModel M) (x : M) : ¬ Membership x x := by
  intro hx
  obtain ⟨s, hs⟩ := h.pairing x x
  obtain ⟨y, hy, hu⟩ := h.foundation s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  have he : y = x := (hs y).mp hy |>.elim id id
  subst y
  exact hu x hx ((hs x).mpr (Or.inl rfl))

/-- Internal regularity and pairing rule out a membership cycle of length two. -/
theorem ZFCModel.not_mem_two_cycle (h : ZFCModel M) {x y : M}
    (hxy : Membership x y) : ¬ Membership y x := by
  intro hyx
  obtain ⟨s, hs⟩ := h.pairing x y
  obtain ⟨z, hz, hdisjoint⟩ := h.foundation s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs z).mp hz with rfl | rfl
  · exact hdisjoint y hyx ((hs y).mpr (Or.inr rfl))
  · exact hdisjoint x hxy ((hs x).mpr (Or.inl rfl))

end FirstOrder.SetTheory
