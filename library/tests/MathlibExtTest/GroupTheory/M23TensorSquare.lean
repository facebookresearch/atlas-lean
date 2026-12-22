/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.M23TensorSquare

/-!
# Consequences of the Mathieu tensor-square decomposition
-/

open scoped TensorProduct
open MathlibExt.GroupTheory.M23TensorSquareWanted.RepresentationTheory

example : ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    10000000 < Fintype.card G ∧ IsSimpleGroup G := by
  obtain ⟨G, group, finite, hcard, hsimple, _⟩ := m23_irrep_tensor_square_decomp
  exact ⟨G, group, finite, by rw [hcard]; decide, hsimple⟩

example : ∃ (G : Type) (_ : Group G)
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ G V),
    ρ.IsIrreducible ∧ Module.finrank ℂ (V ⊗[ℂ] V) = 484 ∧
    Nat.card (@isotypicComponents (MonoidAlgebra ℂ G) (V ⊗[ℂ] V) _ _
      (Module.compHom (V ⊗[ℂ] V)
        (Representation.asAlgebraHom (ρ.tprod ρ)).toRingHom)) = 4 := by
  obtain ⟨G, group, _, _, _, V, add, scalar, ρ, hdim, hsimple, hcount⟩ :=
    m23_irrep_tensor_square_decomp
  refine ⟨G, group, V, add, scalar, ρ, hsimple, ?_, ?_⟩
  · rw [Module.finrank_tensorProduct, hdim]
  · rwa [Nat.card_coe_set_eq]
