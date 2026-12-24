/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Realizing automorphisms by conjugation in a semidirect product

The generator of an infinite cyclic group can act by any prescribed automorphism, since its
order imposes no relation on the image. Conjugation by the corresponding element of the
semidirect product then realizes that automorphism on the normal factor.
-/

public section

namespace SemidirectProduct

/-- **Every automorphism is induced by conjugation in a semidirect product.** Let `α` be an
automorphism of a group `N` and let `a` generate an infinite group `C`. There is a unique
action `θ` of `C` by automorphisms of `N` sending `a` to `α`. In the resulting semidirect
product, the map `n ↦ (n, 1)` embeds `N` as a normal subgroup on which conjugation by
`(1, a)` acts as `α`.

Source: [J. S. Milne, *Group Theory* (version 4.01, 3.16, p. 49)
(not read; unverified)][milne2025gt]. -/
theorem existsUnique_action_conj_inr {N C : Type*} [Group N] [Group C] [Infinite C]
    (α : MulAut N) {a : C} (ha : ∀ c, c ∈ Subgroup.zpowers a) :
    (∃! θ : C →* MulAut N, θ a = α) ∧
      ∀ θ : C →* MulAut N, θ a = α →
        Function.Injective (inl : N → N ⋊[θ] C) ∧
        (inl : N →* N ⋊[θ] C).range.Normal ∧
        ∀ n : N, MulAut.conj (inr a : N ⋊[θ] C) (inl n) = inl (α n) := by
  constructor
  · have hd : orderOf α ∣ orderOf a := by
      rw [Infinite.orderOf_eq_zero_of_forall_mem_zpowers ha]
      exact dvd_zero _
    let θ := monoidHomOfForallMemZpowers ha hd
    have hθ : θ a = α := monoidHomOfForallMemZpowers_apply_gen ha hd
    refine ⟨θ, hθ, fun ψ hψ ↦ ?_⟩
    exact (MonoidHom.eq_iff_eq_on_generator ha ψ θ).mpr (hψ.trans hθ.symm)
  · intro θ hθ
    refine ⟨inl_injective, ?_, ?_⟩
    · rw [range_inl_eq_ker_rightHom]
      infer_instance
    · intro n
      rw [MulAut.conj_apply, ← map_inv, ← inl_aut, hθ]

end SemidirectProduct
