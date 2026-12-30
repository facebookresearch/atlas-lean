/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Powerset
import MathlibExt.GroupTheory.FiniteLatticeSubgroupLatticeEmbeddingKourovka5Problem3

/-!
# Consequences of the positive answer to Kourovka Problem 5.3
-/

open MathlibExt.GroupTheory.FiniteLatticeSubgroupLatticeEmbeddingKourovka5Problem3Wanted

-- The positive answer, unfolded.
example (L : Type) [Lattice L] [Finite L] : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (f : LatticeHom L (Subgroup G)), Function.Injective f :=
  finiteLatticeEmbedsInSubgroupLattice_holds L

-- Every finite lattice also embeds upside down, by the result for the dual lattice.
example (L : Type) [Lattice L] [Finite L] : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (f : L → Subgroup G), Function.Injective f ∧
      ∀ a b, f (a ⊔ b) = f a ⊓ f b ∧ f (a ⊓ b) = f a ⊔ f b := by
  have : Finite Lᵒᵈ := ‹Finite L›
  obtain ⟨G, _, _, f, hf⟩ := finiteLatticeEmbedsInSubgroupLattice_holds Lᵒᵈ
  exact ⟨G, inferInstance, inferInstance, fun a => f (OrderDual.toDual a),
    hf.comp OrderDual.toDual.injective,
    fun a b => ⟨map_inf f (OrderDual.toDual a) (OrderDual.toDual b),
      map_sup f (OrderDual.toDual a) (OrderDual.toDual b)⟩⟩

-- Finiteness of the lattice is needed: a finite group has finitely many subgroups.
example : ¬ ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : LatticeHom ℕ (Subgroup G)),
    Function.Injective f := by
  rintro ⟨G, _, _, f, hf⟩
  have : Finite (Subgroup G) := Finite.of_injective _ (SetLike.coe_injective (A := Subgroup G))
  exact not_injective_infinite_finite f hf
