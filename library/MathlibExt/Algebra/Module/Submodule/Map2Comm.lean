/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# Bilinear maps whose images of submodule pairs are symmetric

For a bilinear map `f : V →ₗ[K] V →ₗ[K] V` over a commutative semiring `K` (for example, over a
field), `Submodule.map₂ f P Q = Submodule.map₂ f Q P` for all submodules `P`, `Q` if and only if
every `f u v` is a scalar multiple of `f v u`.

Taking `P = K ∙ u` and `Q = K ∙ v` gives `f u v ∈ K ∙ f v u`; conversely, the image of the
generators of one side lies in the other.

## Main results

* `Submodule.forall_map₂_comm_iff`
-/

@[expose] public section

namespace Submodule

/-- For a bilinear map `f` over a commutative semiring `K`, `map₂ f P Q = map₂ f Q P` for all
submodules `P`, `Q` if and only if for all `u`, `v` there is `α` with `f u v = α • f v u`.
The case of a vector space over a field is a special case. -/
theorem forall_map₂_comm_iff {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (f : V →ₗ[K] V →ₗ[K] V) :
    (∀ (P Q : Submodule K V), Submodule.map₂ f P Q = Submodule.map₂ f Q P) ↔
    (∀ u v : V, ∃ α : K, f u v = α • f v u) := by
  constructor
  · intro h u v
    have heq := h (Submodule.span K {u}) (Submodule.span K {v})
    rw [Submodule.map₂_span_span, Submodule.map₂_span_span] at heq
    have hmem : f u v ∈ Submodule.span K (Set.image2 (fun a b => f a b) {v} {u}) := by
      rw [← heq]
      apply Submodule.subset_span
      exact ⟨u, Set.mem_singleton u, v, Set.mem_singleton v, rfl⟩
    rw [Set.image2_singleton_left, Set.image_singleton] at hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨α, hα⟩ := hmem
    exact ⟨α, hα.symm⟩
  · intro h P Q
    apply le_antisymm
    · rw [Submodule.map₂_le]
      intro p hp q hq
      obtain ⟨α, hα⟩ := h p q
      rw [hα]
      exact Submodule.smul_mem _ α (Submodule.apply_mem_map₂ f hq hp)
    · rw [Submodule.map₂_le]
      intro q hq p hp
      obtain ⟨α, hα⟩ := h q p
      rw [hα]
      exact Submodule.smul_mem _ α (Submodule.apply_mem_map₂ f hp hq)

end Submodule
