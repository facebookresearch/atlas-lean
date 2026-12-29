/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.HallGroupSelfExtensionKourovka12Problem44

/-!
# Tests for Hall groups and the coordinate action
-/

open Equiv HallGroup
open MathlibExt.GroupTheory.HallGroupSelfExtensionKourovka12Problem44Wanted

/-- Swapping equal endpoints changes no coordinate. -/
example (i x : ℕ) : edge i x x = 1 := by
  funext j
  by_cases h : j = i <;> simp [edge, h]
  rfl

/-- A nontrivial edge remains a nontrivial edge even for an arbitrary automorphism. -/
example (α : MulAut (ℕ → Perm ℕ)) :
    ∃ i a b, a ≠ b ∧ α (edge 0 1 2) = edge i a b :=
  map_edge α 0 (by decide : (1 : ℕ) ≠ 2)

/-- The coordinate action detects the exchange of indices zero and one. -/
example : ∃ ρ : MulAut (ℕ → Perm ℕ) →* Perm ℕ,
    ρ (MulEquiv.arrowCongr (swap 0 1) (MulEquiv.refl (Perm ℕ))) ≠ 1 := by
  obtain ⟨ρ, _, hi⟩ := coordinate_action ℕ
  refine ⟨ρ, fun h => ?_⟩
  obtain ⟨g, hg, _⟩ := hi _ h
  have e := congrFun (MulEquiv.congr_fun hg (edge 0 1 2)) 1
  change g 1 * edge 0 1 2 1 * (g 1)⁻¹ = edge 0 1 2 0 at e
  have he : swap (1 : ℕ) 2 = 1 := by simpa [edge] using e.symm
  exact (by decide : (1 : ℕ) ≠ 2) (swap_eq_one_iff.mp he)

/-- No nontrivial two-point action exists even for an uncountably indexed product. -/
example (J : Type) [Uncountable J] (φ : (J → Perm (J × ℤ × J)) →* Perm (Fin 2)) :
    φ = 1 := by
  have h := Cardinal.aleph0_lt_mk (α := J)
  exact MonoidHom.ext (small_image h ((Cardinal.lt_aleph0_of_finite _).trans h) φ)

/-- The witness works for every ambient group, with no choice of section in the hypotheses. -/
example : ∃ (G : Type) (_ : Group G), Nontrivial G ∧
    ∀ (H : Type) [Group H] (N : Subgroup H) [N.Normal],
      Nonempty (N ≃* G) → Nonempty ((H ⧸ N) ≃* G) → Nonempty (H ≃* G) :=
  existsGroupIsoToSelfExtensions_holds
