/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartProjection
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFinitePageMaps

/-! # Native infinity functor compatibility with actual finite-page-start restriction -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F : SpectralSequence C c r₀}

/-- Native page-map components are natural through an arithmetic equality of page indices. -/
theorem nativePageXIsoOfEq_naturality (φ : E ⟶ F) (pq : κ) (r s : ℤ)
    (h : r = s) (hr : r₀ ≤ r) :
    (φ.hom r hr).f pq ≫ (F.pageXIsoOfEq pq r s h hr).hom =
      (E.pageXIsoOfEq pq r s h hr).hom ≫ (φ.hom s (by omega)).f pq := by
  cases h
  simp only [pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- The actual restarted initial-page arithmetic chart preserves the original native page maps. -/
theorem nativeRestartInitialPageXIso_naturality (φ : E ⟶ F) (pq : κ) (N : ℕ) :
    ((restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)).hom
        ((r₀ + (N : ℤ)) + (0 : ℕ)) (by omega)).f pq ≫
      (nativeRestartPageXIso F pq N 0).hom =
        (nativeRestartPageXIso E pq N 0).hom ≫ (φ.hom (r₀ + (N : ℤ)) (by omega)).f pq := by
  simpa only [nativeRestartPageXIso, restrictStartMap, Nat.add_zero] using
    nativePageXIsoOfEq_naturality φ pq ((r₀ + (N : ℤ)) + (0 : ℕ))
      (r₀ + ((N + 0 : ℕ) : ℤ)) (by omega) (by omega)

/-- The original infinity-cycle restart maps preserve every actual native
spectral-sequence morphism. -/
@[reassoc]
theorem nativeRestartInfinityCyclesMap_naturality (φ : E ⟶ F) (pq : κ) (N : ℕ) :
    nativeRestartInfinityCyclesMap E pq N ≫
        nativeInfinityCyclesMap (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)) pq =
      nativeInfinityCyclesMap φ pq ≫ nativeRestartInfinityCyclesMap F pq N := by
  apply (cancel_mono
    ((nativeInfinityCycles (F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).arrow ≫
      (nativeRestartPageXIso F pq N 0).hom)).1
  simp only [Category.assoc, nativeInfinityCyclesMap_arrow_assoc]
  rw [nativeRestartInitialPageXIso_naturality]
  rw [nativeRestartInfinityCyclesMap_finiteProjection_assoc,
    nativeRestartInfinityCyclesMap_finiteProjection]
  have hStage : nativeInfinityCyclesMap φ pq ≫ nativeInfinityCyclesToStage F pq N =
      nativeInfinityCyclesToStage E pq N ≫ nativeCyclesMap φ pq N := by
    apply (cancel_mono (nativeCycles F pq N).arrow).1
    simp only [nativeInfinityCyclesToStage, Category.assoc, Subobject.ofLE_arrow,
      Subobject.ofLE_arrow_assoc, nativeInfinityCyclesMap_arrow, nativeCyclesMap_arrow]
  symm
  rw [← Category.assoc, hStage, Category.assoc,
    nativeFinitePageProjection_naturality, ← Category.assoc]

/-- The genuine native infinity-page restart isomorphism is natural for all original
native spectral-sequence morphisms, including noninvertible coefficient transformations. -/
theorem nativeInfinityRestrictStartIso_naturality (φ : E ⟶ F) (pq : κ) (N : ℕ) :
    nativeInfinityMap φ pq ≫ (nativeInfinityRestrictStartIso F pq N).hom =
      (nativeInfinityRestrictStartIso E pq N).hom ≫
        nativeInfinityMap (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)) pq := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  simp only [Category.assoc, nativeInfinityPageProjection_map_assoc,
    nativeInfinityRestrictStartIso_projection, nativeInfinityRestrictStartIso_projection_assoc,
    nativeInfinityPageProjection_map]
  rw [nativeRestartInfinityCyclesMap_naturality_assoc]

/-- Actual finite-page-start restriction preserves the genuine native infinity
functor by the original cycle and boundary quotient comparison. -/
def nativeInfinityRestrictStartNatIso (pq : κ) (N : ℕ) :
    nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq ≅
      restrictStartFunctor (C := C) (c := c) (r₀ := r₀) (r₁ := r₀ + (N : ℤ)) (by omega) ⋙
        nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀ + (N : ℤ)) pq :=
  NatIso.ofComponents (fun E => nativeInfinityRestrictStartIso E pq N)
    (fun φ => nativeInfinityRestrictStartIso_naturality φ pq N)

end CategoryTheory.SpectralSequence
