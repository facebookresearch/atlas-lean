/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Conjugacy of subgroups along a surjective homomorphism

For a surjective homomorphism `h : G₁ →* G₂`, subgroups `A`, `B` of `G₂` are conjugate if and only if
their preimages `A.comap h`, `B.comap h` are conjugate in `G₁`.

## Main declarations

* `Subgroup.exists_conj_iff_exists_conj_comap_of_surjective`
-/

@[expose] public section

namespace Subgroup

/-- Along a surjective homomorphism, two subgroups are conjugate if and only if their preimages are
conjugate. -/
theorem exists_conj_iff_exists_conj_comap_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : G₁ →* G₂) (hh : Function.Surjective h)
    (A B : Subgroup G₂) :
    (∃ g : G₂, ∀ x, x ∈ A ↔ g⁻¹ * x * g ∈ B) ↔
    (∃ g : G₁, ∀ x, x ∈ A.comap h ↔ g⁻¹ * x * g ∈ B.comap h) := by
  constructor
  · rintro ⟨g₂, hg₂⟩
    obtain ⟨g₁, rfl⟩ := hh g₂
    refine ⟨g₁, fun x => ?_⟩
    simp only [Subgroup.mem_comap, map_mul, map_inv]
    exact hg₂ (h x)
  · rintro ⟨g₁, hg₁⟩
    refine ⟨h g₁, fun x₂ => ?_⟩
    obtain ⟨x₁, rfl⟩ := hh x₂
    have := hg₁ x₁
    simp only [Subgroup.mem_comap, map_mul, map_inv] at this
    exact this

end Subgroup
