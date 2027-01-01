/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.AlternatingRoot
public import MathlibExt.GroupTheory.WiegoldNormalRank.PerfectLineAction

/-!
# An infinite perfect free product with relative stackings

Use a single perfect factor for all relators. The ordered representation and its fixed point may
vary with the relator, but the factor and the free product do not.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Function Monoid.Coprod

/-- In one infinite finitely generated perfect free product, each primitive cyclically alternating
word has a fixed basepoint with distinct proper prefix images in an ordered action. -/
public theorem exists_stacked_perfect_free_product :
    ∃ (A : Type) (_ : Group A), Nontrivial A ∧ Infinite (A ∗ A) ∧ Group.FG (A ∗ A) ∧
      Group.IsPerfect (A ∗ A) ∧ ∀ (g : ℕ → A) (n : ℕ), Periodic g n → 0 < n → n % 2 = 0 →
        (∀ i, g i ≠ 1) → (∀ (u : A ∗ A) (k : ℕ), 1 < k → alternatingPrefix g n ≠ u ^ k) →
        ∃ (σ : A ∗ A →* Lex (Fin (n * n) → ℝ) ≃o Lex (Fin (n * n) → ℝ))
          (x : Lex (Fin (n * n) → ℝ)), σ (alternatingPrefix g n)⁻¹ x = x ∧
            Injective (fun i : Fin n ↦ σ (alternatingPrefix g i.val)⁻¹ x) := by
  obtain ⟨A, groupA, ntA, infA, fgA, perfA, ρ, hρ⟩ := perfect_factor_with_line_action
  refine ⟨A, groupA, ntA, Infinite.of_injective _ inl_injective, inferInstance, inferInstance, ?_⟩
  intro g n hg hn he hne hp
  exact stacking_of_not_proper_power ρ hρ hg hn he
    (fun i h ↦ hne i (hρ (h.trans (map_one ρ).symm))) hp

end MathlibExt.GroupTheory.WiegoldNormalRank
