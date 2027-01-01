/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Equivariant isomorphisms of Galois extensions

Let `K₁'/K₁` and `K₂'/K₂` be Galois extensions and `ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)`. A ring
isomorphism `σ : K₂' ≃+* K₁'` with `σ (ϕ g y) = g (σ y)` maps `K₂` onto `K₁` and satisfies
`ϕ g = σ⁻¹ ∘ g ∘ σ`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {K₁ K₂ K₁' K₂' : Type*} [Field K₁] [Field K₂] [Field K₁'] [Field K₂'] [Algebra K₁ K₁']
  [Algebra K₂ K₂']

-- For Galois extensions `K₁'/K₁` and `K₂'/K₂`, an equivariant isomorphism `σ : K₂' ≃+* K₁'` maps
-- the image of `K₂` onto that of `K₁`.
theorem range_map_eq_of_equivariant [IsGalois K₁ K₁'] [IsGalois K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (σ : K₂' ≃+* K₁')
    (hσ : ∀ (g : Gal(K₁'/K₁)) (y : K₂'), σ (ϕ g y) = g (σ y)) :
    (algebraMap K₂ K₂').range.map σ.toRingHom = (algebraMap K₁ K₁').range := by
  ext x
  simp only [Subring.mem_map, RingHom.mem_range]
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    have : σ (algebraMap K₂ K₂' a) ∈ Set.range (algebraMap K₁ K₁') := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro g
      rw [← hσ, AlgEquiv.commutes]
    exact this
  · rintro ⟨a, rfl⟩
    refine ⟨σ.symm (algebraMap K₁ K₁' a), ?_, by simp⟩
    have : σ.symm (algebraMap K₁ K₁' a) ∈ Set.range (algebraMap K₂ K₂') := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro h
      obtain ⟨g, rfl⟩ := ϕ.surjective h
      apply σ.injective
      rw [hσ, RingEquiv.apply_symm_apply, AlgEquiv.commutes]
    exact this

-- An equivariant isomorphism `σ : K₂' ≃+* K₁'` satisfies `ϕ g = σ⁻¹ ∘ g ∘ σ`.
theorem conj_eq_of_equivariant (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (σ : K₂' ≃+* K₁')
    (hσ : ∀ (g : Gal(K₁'/K₁)) (y : K₂'), σ (ϕ g y) = g (σ y)) (g : Gal(K₁'/K₁)) :
    (ϕ g).toRingEquiv = σ.trans (g.toRingEquiv.trans σ.symm) := by
  ext y
  change ϕ g y = σ.symm (g (σ y))
  rw [← hσ, RingEquiv.symm_apply_apply]

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
