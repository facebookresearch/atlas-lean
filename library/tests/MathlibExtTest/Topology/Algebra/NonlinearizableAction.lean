/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.NonlinearizableAction

/-! # Tests for `MathlibExt.Topology.Algebra.NonlinearizableAction` -/

open MathlibExt.Topology.ScottishBook183Wanted

namespace MathlibExtTest.Topology.Algebra.NonlinearizableAction

-- The refuted claim, written out: a compact, connected, locally connected group acts continuously
-- on some `ℝⁿ`, and every homeomorphism leaves some transformation of the group nonlinear.
example : ∃ (n : ℕ) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MulAction G (Fin n → ℝ)),
    CompactSpace G ∧ ConnectedSpace G ∧ LocallyConnectedSpace G ∧ IsTopologicalGroup G ∧
      ContinuousSMul G (Fin n → ℝ) ∧ ∀ φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ∃ g : G,
        ∀ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∃ x, φ (g • x) ≠ L (φ x) := by
  by_contra h
  push Not at h
  exact bogolyubov183_refuted fun n G _ _ _ _ _ _ _ _ ↦
    h n G _ _ _ inferInstance inferInstance inferInstance inferInstance inferInstance

-- The conclusion of the claim holds for an action by linear maps, in the coordinates given.
example {n : ℕ} {G : Type} [Monoid G] [DistribMulAction G (Fin n → ℝ)]
    [SMulCommClass G ℝ (Fin n → ℝ)] :
    ∃ φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ∀ g : G,
      ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ x, φ (g • x) = L (φ x) :=
  ⟨.refl _, fun g ↦ ⟨DistribSMul.toLinearMap ℝ _ g, fun _ ↦ rfl⟩⟩

-- In dimension zero the conclusion of the claim holds for every action.
example {G : Type} [Monoid G] [MulAction G (Fin 0 → ℝ)] :
    ∃ φ : (Fin 0 → ℝ) ≃ₜ (Fin 0 → ℝ), ∀ g : G,
      ∃ L : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ), ∀ x, φ (g • x) = L (φ x) :=
  ⟨.refl _, fun _ ↦ ⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩

end MathlibExtTest.Topology.Algebra.NonlinearizableAction
