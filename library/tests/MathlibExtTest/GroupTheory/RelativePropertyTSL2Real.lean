/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.RelativePropertyTSL2Real

/-! Tests for relative property (T) on the real special affine group. -/

namespace MathlibExtTest.GroupTheory.RelativePropertyTSL2Real

open MathlibExt.GroupTheory.KazhdanPropertyTWanted

private noncomputable def action :
    Matrix.SpecialLinearGroup (Fin 2) ℝ →* MulAut (Multiplicative (Fin 2 → ℝ)) where
  toFun A := AddEquiv.toMultiplicative A.toLin'.toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' A B := by rw [map_mul]; rfl

local notation "G" => SemidirectProduct _ _ action

noncomputable local instance instTopology : TopologicalSpace G :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

-- The uniform pair works in particular for a representation with almost invariant vectors.
example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Representation ℂ G E) (hπ : ∀ g ξ, ‖π g ξ‖ = ‖ξ‖)
    (hc : ∀ ξ, Continuous fun g => π g ξ) (ha : AlmostHasInvariantVectors π) :
    ∃ η : E, η ≠ 0 ∧ ∀ v : Fin 2 → ℝ, π (SemidirectProduct.inl (.ofAdd v)) η = η := by
  obtain ⟨Q, ε, hQ, hε, h⟩ := relativePropertyT_sl2Real_semidirect_plane
  exact h E π hπ hc (ha Q ε hQ hε)

-- In dimension one the trivial representation has an admissible vector for the very pair
-- supplied by the theorem, without assuming any a priori bound on the compact set.
example : ∃ η : ℂ, η ≠ 0 ∧ ∀ v : Fin 2 → ℝ,
    Representation.trivial ℂ G ℂ (SemidirectProduct.inl (.ofAdd v)) η = η := by
  obtain ⟨Q, ε, _, hε, h⟩ := relativePropertyT_sl2Real_semidirect_plane
  have hc (x : ℂ) : Continuous (fun _ : G => x) := continuous_const
  refine h ℂ (Representation.trivial ℂ G ℂ) (fun _ _ => rfl) hc
    ⟨1, one_ne_zero, fun g _ => ?_⟩
  change ‖(1 : ℂ) - 1‖ < ε * ‖(1 : ℂ)‖
  simpa using hε

end MathlibExtTest.GroupTheory.RelativePropertyTSL2Real
