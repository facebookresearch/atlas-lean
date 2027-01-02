/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.DimensionOne

/-!
# Tests for discrete valuation rings as Noetherian local rings of dimension one

These examples use `IsDiscreteValuationRing.tfae_ringKrullDim_eq_one` in both directions and
check the boundary case of a field.
-/

@[expose] public section

open IsLocalRing

/-- A Noetherian local ring of dimension one with principal maximal ideal is a domain and a
discrete valuation ring; the domain property is not assumed. -/
example (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) (h : (maximalIdeal R).IsPrincipal) :
    ∃ _ : IsDomain R, IsDiscreteValuationRing R := by
  rw [← (IsDiscreteValuationRing.tfae_ringKrullDim_eq_one R).out 1 3 rfl rfl]
  exact ⟨inferInstance, inferInstance, hdim, h⟩

/-- A discrete valuation ring is a regular local ring of dimension one. -/
example (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    IsRegularLocalRing R ∧ ringKrullDim R = 1 := by
  rw [(IsDiscreteValuationRing.tfae_ringKrullDim_eq_one R).out 2 3 rfl rfl]
  exact ⟨inferInstance, inferInstance⟩

/-- A field is Noetherian and local with principal maximal ideal, but it does not satisfy the
first condition: its dimension is zero. -/
example (K : Type*) [Field K] :
    ¬(IsNoetherianRing K ∧
      ∃ _ : IsLocalRing K, ringKrullDim K = 1 ∧ (maximalIdeal K).IsPrincipal) := by
  rw [(IsDiscreteValuationRing.tfae_ringKrullDim_eq_one K).out 1 3 rfl rfl]
  rintro ⟨_, h⟩
  exact h.not_a_field' maximalIdeal_eq_bot
