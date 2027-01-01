/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SymmetricGroupEqualCharacterDegreesKourovka16Problem67

open MathlibExt.GroupTheory.SymmetricGroupEqualCharacterDegreesKourovka16Problem67Wanted
open Matrix

-- Dimension zero is excluded even though the representation space has just one subspace.
example {G : Type*} [Group G] (ρ : G →* GL (Fin 0) ℂ) : ¬ IsIrreducibleRep ρ :=
  fun h => (Nat.lt_irrefl 0) h.1

-- Every representation is equivalent to itself, so the theorem asks for different ones.
example {G : Type*} [Group G] {n : ℕ} (ρ : G →* GL (Fin n) ℂ) : IsEquivalentRep ρ ρ :=
  ⟨1, fun g => by simp⟩

-- The statement for two representations, with the quantifiers spelled out.
example : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (d : ℕ) (ρ σ : Equiv.Perm (Fin n) →* GL (Fin d) ℂ),
    IsIrreducibleRep ρ ∧ IsIrreducibleRep σ ∧ ¬ IsEquivalentRep ρ σ := by
  obtain ⟨n₀, h⟩ := symmetricGroupManyCharactersOfEqualDegree_holds 2
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨d, ρ, hirr, hne⟩ := h n hn
  exact ⟨d, ρ 0, ρ 1, hirr 0, hirr 1, hne 0 1 (by decide)⟩
