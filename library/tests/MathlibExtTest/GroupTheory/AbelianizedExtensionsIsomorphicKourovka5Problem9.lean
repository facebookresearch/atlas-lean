/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AbelianizedExtensionsIsomorphicKourovka5Problem9
import MathlibExt.GroupTheory.RelationCover.Paths
import MathlibExt.GroupTheory.RelationCover.IntegralMoves
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Finiteness.Basic

/-! # Isomorphisms over the presented group -/

open MathlibExt.GroupTheory.AbelianizedExtensionsIsomorphicKourovka5Problem9Wanted
open MathlibExt.GroupTheory.RelationCover Function

-- The isomorphism identifies the kernels on representatives, including in rank zero.
example (G : Type) [Group G] [Finite G] (π ρ : FreeGroup (Fin (Group.rank G + 1)) →* G)
    (hπ : Surjective π) (hρ : Surjective ρ) :
    ∃ θ : FreeGroup (Fin (Group.rank G + 1)) ⧸ ⁅π.ker, π.ker⁆ ≃*
        FreeGroup (Fin (Group.rank G + 1)) ⧸ ⁅ρ.ker, ρ.ker⁆,
      ∀ x y, θ (QuotientGroup.mk x) = QuotientGroup.mk y → (x ∈ π.ker ↔ y ∈ ρ.ker) := by
  obtain ⟨θ, hθ⟩ := abelianizedExtensionsIsomorphic_holds G π ρ hπ hρ
  exact ⟨θ, fun x y h => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hθ x y h]⟩

-- A permutation of the generators gives a common boundary even without finiteness of G.
example {G : Type*} [Group G] {n : ℕ} (π ρ : FreeGroup (Fin n) →* G)
    (hπ : Surjective π) (hρ : Surjective ρ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, π (FreeGroup.of (σ i)) = ρ (FreeGroup.of i)) :
    Nonempty (FreeGroup (Fin n) ⧸ ⁅π.ker, π.ker⁆ ≃* FreeGroup (Fin n) ⧸ ⁅ρ.ker, ρ.ker⁆) := by
  let B := Pi.basisFun (MonoidAlgebra ℤ G) (Fin n)
  let D := B.constr ℤ fun i => MonoidAlgebra.of ℤ G (π (FreeGroup.of i)) - 1
  obtain ⟨e, _⟩ := equiv_of_common_boundary π B ρ (B.reindex σ.symm) hπ hρ D
    (fun i => Module.Basis.constr_basis ..) (by
      intro i
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, ← h]
      exact Module.Basis.constr_basis ..)
  exact ⟨e⟩

-- In a finite two-generated module the cyclic multiple may be zero.
example {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite M]
    (t : R × R →ₗ[R] M) (ht : Surjective t)
    (f g : R × R × R →ₗ[R] M) (hf : Surjective f) (hg : Surjective g) :
    ∃ e : (R × R × R) ≃ₗ[R] R × R × R, ∀ z, f (e z) = g z := by
  have : Module.Finite ℤ M := Module.Finite.of_finite
  exact exists_equiv_of_cyclic_multiple (Nat.card M) 0 Nat.card_pos
    (fun x => ⟨0, by simp⟩) t ht LinearMap.id 1 rfl f g hf hg
