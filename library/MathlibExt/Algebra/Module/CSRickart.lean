/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# CS Rickart modules that are K-nonsingular are Rickart

A module `M` is *CS Rickart* if the kernel of every endomorphism is essential in a direct summand
`range e` with `e` idempotent, *K-nonsingular* if an endomorphism with essential kernel vanishes, and
*Rickart* if the kernel of every endomorphism is a direct summand `range e` with `e` idempotent. A
CS Rickart, K-nonsingular module is Rickart. The three conditions are stated inline in terms of
idempotent endomorphisms and essential submodules (`K ⊓ N = ⊥ → K = ⊥`).

## Main declarations

* `Module.exists_idempotent_ker_eq_range_of_csRickart_of_kNonsingular`
-/

@[expose] public section

open LinearMap Submodule

namespace Module

/-- Let `M` be a module over a semiring `R` (additive inverses are not needed). If the kernel of
every endomorphism is essential in the range of an idempotent endomorphism (CS Rickart) and
endomorphisms with essential kernel vanish (K-nonsingular), then the kernel of every endomorphism
is the range of an idempotent endomorphism (Rickart). -/
theorem exists_idempotent_ker_eq_range_of_csRickart_of_kNonsingular {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M]
    (hCS : ∀ φ : M →ₗ[R] M, ∃ e : M →ₗ[R] M, e ∘ₗ e = e ∧
      ker φ ≤ range e ∧ ∀ K : Submodule R M, K ≤ range e → K ⊓ ker φ = ⊥ → K = ⊥)
    (hKN : ∀ φ : M →ₗ[R] M, (∀ K : Submodule R M, K ⊓ ker φ = ⊥ → K = ⊥) → φ = 0) :
    ∀ φ : M →ₗ[R] M, ∃ e : M →ₗ[R] M, e ∘ₗ e = e ∧ ker φ = range e := by
  intro φ
  obtain ⟨e, he_idem, hker_le, hess⟩ := hCS φ
  refine ⟨e, he_idem, ?_⟩
  apply le_antisymm hker_le
  suffices h : φ ∘ₗ e = 0 by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    have : (φ ∘ₗ e) y = 0 := by rw [h]; rfl
    rw [comp_apply] at this
    rw [← hy]
    exact mem_ker.mpr this
  apply hKN
  intro K hK
  have hker_e_le : ker e ≤ ker (φ ∘ₗ e) := by
    intro x hx
    rw [mem_ker] at *
    rw [comp_apply, hx, map_zero]
  have hK_inter_ker_e : K ⊓ ker e = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left K hker_e_le) (le_of_eq hK))
  have hmap_inter : map e K ⊓ ker φ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hy_map, hy_ker⟩ := mem_inf.mp hy
    obtain ⟨k, hk_mem, hk_eq⟩ := mem_map.mp hy_map
    have hk_in_ker_comp : k ∈ ker (φ ∘ₗ e) := by
      rw [mem_ker]
      rw [comp_apply, hk_eq]
      exact mem_ker.mp hy_ker
    have hk_in_inter : k ∈ K ⊓ ker (φ ∘ₗ e) := mem_inf.mpr ⟨hk_mem, hk_in_ker_comp⟩
    rw [hK] at hk_in_inter
    rw [mem_bot] at hk_in_inter ⊢
    rw [← hk_eq, hk_in_inter, map_zero]
  have hmap_bot : map e K = ⊥ := hess _ LinearMap.map_le_range hmap_inter
  have hK_le_ker_e : K ≤ ker e := by
    intro x hx
    have hex : e x ∈ map e K := mem_map_of_mem hx
    rw [hmap_bot] at hex
    exact mem_ker.mpr ((Submodule.mem_bot R).mp hex)
  rw [eq_bot_iff]
  intro x hx
  have hxe : x ∈ K ⊓ ker e := mem_inf.mpr ⟨hx, hK_le_ker_e hx⟩
  rw [hK_inter_ker_e] at hxe
  exact hxe

end Module
