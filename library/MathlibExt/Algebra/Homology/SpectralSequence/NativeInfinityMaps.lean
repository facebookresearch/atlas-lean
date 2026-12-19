/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityPage

/-! # Functoriality of genuine native infinity cycles, boundaries and pages -/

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
  {E F G : SpectralSequence C c r₀}

local notation "first" φ pq => (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq

/-- Native spectral-sequence maps preserve every actual finite cycle subobject. -/
theorem nativeCycles_exists_le (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    (Subobject.«exists» (first φ pq)).obj (nativeCycles E pq k) ≤ nativeCycles F pq k :=
  Subobject.exists_le_of_comm _ (nativeCyclesMap φ pq k) (nativeCyclesMap_arrow φ pq k)

/-- Native spectral-sequence maps preserve every actual finite boundary subobject. -/
theorem nativeBoundaries_exists_le (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    (Subobject.«exists» (first φ pq)).obj (nativeBoundaries E pq k) ≤ nativeBoundaries F pq k :=
  Subobject.exists_le_of_comm _ (nativeBoundariesMap φ pq k) (nativeBoundariesMap_arrow φ pq k)

/-- The image of genuine infinity cycles lies in the target's genuine cycle intersection. -/
theorem nativeInfinityCycles_exists_le (φ : E ⟶ F) (pq : κ) :
    (Subobject.«exists» (first φ pq)).obj (nativeInfinityCycles E pq) ≤
      nativeInfinityCycles F pq := by
  apply le_iInf
  intro k
  have gc := (Subobject.existsPullbackAdj (first φ pq)).gc
  exact (gc.monotone_l (iInf_le (nativeCycles E pq) k)).trans
    (nativeCycles_exists_le φ pq k)

/-- The image of genuine infinity boundaries lies in the target's genuine boundary union. -/
theorem nativeInfinityBoundaries_exists_le (φ : E ⟶ F) (pq : κ) :
    (Subobject.«exists» (first φ pq)).obj (nativeInfinityBoundaries E pq) ≤
      nativeInfinityBoundaries F pq := by
  have gc := (Subobject.existsPullbackAdj (first φ pq)).gc
  apply (gc _ _).2
  apply iSup_le
  intro k
  apply (gc _ _).1
  exact (nativeBoundaries_exists_le φ pq k).trans (le_iSup (nativeBoundaries F pq) k)

/-- The first-page component factors through the target's genuine infinity cycles. -/
theorem nativeInfinityCycles_factors (φ : E ⟶ F) (pq : κ) :
    (nativeInfinityCycles F pq).Factors ((nativeInfinityCycles E pq).arrow ≫ first φ pq) := by
  have gc := (Subobject.existsPullbackAdj (first φ pq)).gc
  exact (Limits.pullback_factors_iff (first φ pq) _ _).1
    (Subobject.factors_of_le _ ((gc _ _).1 (nativeInfinityCycles_exists_le φ pq))
      (Subobject.factors_self _))

/-- The first-page component factors through the target's genuine infinity boundaries. -/
theorem nativeInfinityBoundaries_factors (φ : E ⟶ F) (pq : κ) :
    (nativeInfinityBoundaries F pq).Factors
      ((nativeInfinityBoundaries E pq).arrow ≫ first φ pq) := by
  have gc := (Subobject.existsPullbackAdj (first φ pq)).gc
  exact (Limits.pullback_factors_iff (first φ pq) _ _).1
    (Subobject.factors_of_le _ ((gc _ _).1 (nativeInfinityBoundaries_exists_le φ pq))
      (Subobject.factors_self _))

/-- The map on genuine infinity cycles is the original first-page component restricted
to the actual cycle intersections. -/
def nativeInfinityCyclesMap (φ : E ⟶ F) (pq : κ) :
    (nativeInfinityCycles E pq : C) ⟶ (nativeInfinityCycles F pq : C) :=
  (nativeInfinityCycles F pq).factorThru
    ((nativeInfinityCycles E pq).arrow ≫ first φ pq) (nativeInfinityCycles_factors φ pq)

/-- The map on genuine infinity boundaries is the original first-page component restricted
to the actual boundary unions. -/
def nativeInfinityBoundariesMap (φ : E ⟶ F) (pq : κ) :
    (nativeInfinityBoundaries E pq : C) ⟶ (nativeInfinityBoundaries F pq : C) :=
  (nativeInfinityBoundaries F pq).factorThru
    ((nativeInfinityBoundaries E pq).arrow ≫ first φ pq) (nativeInfinityBoundaries_factors φ pq)

@[reassoc (attr := simp)]
theorem nativeInfinityCyclesMap_arrow (φ : E ⟶ F) (pq : κ) :
    nativeInfinityCyclesMap φ pq ≫ (nativeInfinityCycles F pq).arrow =
      (nativeInfinityCycles E pq).arrow ≫ first φ pq := Subobject.factorThru_arrow _ _ _

@[reassoc (attr := simp)]
theorem nativeInfinityBoundariesMap_arrow (φ : E ⟶ F) (pq : κ) :
    nativeInfinityBoundariesMap φ pq ≫ (nativeInfinityBoundaries F pq).arrow =
      (nativeInfinityBoundaries E pq).arrow ≫ first φ pq := Subobject.factorThru_arrow _ _ _

/-- The original boundary-to-cycle square commutes on the genuine infinity subobjects. -/
@[reassoc]
theorem nativeInfinityMap_boundary_square (φ : E ⟶ F) (pq : κ) :
    nativeInfinityBoundaryInclusion E pq ≫ nativeInfinityCyclesMap φ pq =
      nativeInfinityBoundariesMap φ pq ≫ nativeInfinityBoundaryInclusion F pq := by
  apply (cancel_mono (nativeInfinityCycles F pq).arrow).1
  simp only [Category.assoc, nativeInfinityCyclesMap_arrow,
    nativeInfinityBoundaryInclusion_arrow, nativeInfinityBoundaryInclusion_arrow_assoc,
    nativeInfinityBoundariesMap_arrow]

/-- The native infinity-page map is the actual cokernel map of the original
boundary-to-cycle square. -/
def nativeInfinityMap (φ : E ⟶ F) (pq : κ) :
    nativeInfinityPage E pq ⟶ nativeInfinityPage F pq :=
  cokernel.map (nativeInfinityBoundaryInclusion E pq) (nativeInfinityBoundaryInclusion F pq)
    (nativeInfinityBoundariesMap φ pq) (nativeInfinityCyclesMap φ pq)
    (nativeInfinityMap_boundary_square φ pq)

@[reassoc (attr := simp)]
theorem nativeInfinityPageProjection_map (φ : E ⟶ F) (pq : κ) :
    nativeInfinityPageProjection E pq ≫ nativeInfinityMap φ pq =
      nativeInfinityCyclesMap φ pq ≫ nativeInfinityPageProjection F pq := by
  exact cokernel.π_desc _ _ _

@[simp]
theorem nativeInfinityCyclesMap_id (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityCyclesMap (𝟙 E) pq = 𝟙 _ := by
  apply (cancel_mono (nativeInfinityCycles E pq).arrow).1
  simp only [nativeInfinityCyclesMap_arrow, SpectralSequence.id_hom,
    HomologicalComplex.id_f, Category.comp_id, Category.id_comp]

@[simp]
theorem nativeInfinityCyclesMap_comp (φ : E ⟶ F) (ψ : F ⟶ G) (pq : κ) :
    nativeInfinityCyclesMap (φ ≫ ψ) pq = nativeInfinityCyclesMap φ pq ≫
      nativeInfinityCyclesMap ψ pq := by
  apply (cancel_mono (nativeInfinityCycles G pq).arrow).1
  simp only [Category.assoc, nativeInfinityCyclesMap_arrow, SpectralSequence.comp_hom,
    HomologicalComplex.comp_f]

@[simp]
theorem nativeInfinityBoundariesMap_id (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityBoundariesMap (𝟙 E) pq = 𝟙 _ := by
  apply (cancel_mono (nativeInfinityBoundaries E pq).arrow).1
  simp only [nativeInfinityBoundariesMap_arrow, SpectralSequence.id_hom,
    HomologicalComplex.id_f, Category.comp_id, Category.id_comp]

@[simp]
theorem nativeInfinityBoundariesMap_comp (φ : E ⟶ F) (ψ : F ⟶ G) (pq : κ) :
    nativeInfinityBoundariesMap (φ ≫ ψ) pq = nativeInfinityBoundariesMap φ pq ≫
      nativeInfinityBoundariesMap ψ pq := by
  apply (cancel_mono (nativeInfinityBoundaries G pq).arrow).1
  simp only [Category.assoc, nativeInfinityBoundariesMap_arrow, SpectralSequence.comp_hom,
    HomologicalComplex.comp_f]

@[simp]
theorem nativeInfinityMap_id (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityMap (𝟙 E) pq = 𝟙 _ := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  simp only [nativeInfinityPageProjection_map, nativeInfinityCyclesMap_id,
    Category.comp_id, Category.id_comp]

@[simp]
theorem nativeInfinityMap_comp (φ : E ⟶ F) (ψ : F ⟶ G) (pq : κ) :
    nativeInfinityMap (φ ≫ ψ) pq = nativeInfinityMap φ pq ≫ nativeInfinityMap ψ pq := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  simp only [nativeInfinityPageProjection_map_assoc, nativeInfinityPageProjection_map,
    nativeInfinityCyclesMap_comp, Category.assoc]

/-- The genuine infinity page at a specified index is functorial in native spectral sequences. -/
def nativeInfinityPageFunctor (pq : κ) : SpectralSequence C c r₀ ⥤ C where
  obj E := nativeInfinityPage E pq
  map φ := nativeInfinityMap φ pq
  map_id E := nativeInfinityMap_id E pq
  map_comp φ ψ := nativeInfinityMap_comp φ ψ pq

/-- A zero first-page component has zero map on genuine infinity cycles. -/
theorem nativeInfinityCyclesMap_eq_zero_of_first_eq_zero (φ : E ⟶ F) (pq : κ)
    (h : first φ pq = 0) : nativeInfinityCyclesMap φ pq = 0 := by
  apply (cancel_mono (nativeInfinityCycles F pq).arrow).1
  simp only [nativeInfinityCyclesMap_arrow, h, comp_zero, zero_comp]

/-- A zero first-page component has zero map on the genuine infinity page. -/
theorem nativeInfinityMap_eq_zero_of_first_eq_zero (φ : E ⟶ F) (pq : κ)
    (h : first φ pq = 0) : nativeInfinityMap φ pq = 0 := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  simp only [nativeInfinityPageProjection_map,
    nativeInfinityCyclesMap_eq_zero_of_first_eq_zero φ pq h, zero_comp, comp_zero]

end CategoryTheory.SpectralSequence
