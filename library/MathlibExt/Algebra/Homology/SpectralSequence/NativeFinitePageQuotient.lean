/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeCycleBoundaryStages

/-!
# Finite pages as quotients of cycle stages

At a finite offset from the starting page, the cokernel of the boundary
inclusion into the cycle subobject is isomorphic to the corresponding page.
The isomorphism identifies the cokernel projection with the page projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The original finite boundary-to-cycle inclusion. -/
def nativeBoundaryInclusion (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeBoundaries E pq k : C) ⟶ (nativeCycles E pq k : C) :=
  Subobject.ofLE _ _ (nativeBoundaries_le_cycles E pq k)

/-- The inclusion of the boundaries into the cycles commutes with the inclusions into the initial
page. -/
@[reassoc (attr := simp)]
theorem nativeBoundaryInclusion_arrow (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaryInclusion E pq k ≫ (nativeCycles E pq k).arrow =
      (nativeBoundaries E pq k).arrow := Subobject.ofLE_arrow _

/-- The original finite-page quotient is the actual cokernel of its boundary inclusion. -/
def nativeStageQuotient (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) : C :=
  cokernel (nativeBoundaryInclusion E pq k)

/-- The original finite-page projection is read through the actual cycle representative. -/
def nativeFinitePageProjection (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeCycles E pq k : C) ⟶ (E.page (r₀ + (k : ℤ)) (by omega)).X pq :=
  (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫
    (nativeStage E pq k).projection

/-- The projection from the cycles at offset `k` to the page at offset `k` is an epimorphism. -/
instance nativeFinitePageProjection_epi (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Epi (nativeFinitePageProjection E pq k) := by
  let s := nativeStage E pq k
  letI : Mono s.inclusion := s.mono_inclusion
  let e : (Subobject.mk s.inclusion : C) ≅ s.Z := Subobject.underlyingIso s.inclusion
  letI : Epi e.hom := inferInstance
  change Epi (e.hom ≫ s.projection)
  exact (epi_comp_iff_of_epi e.hom s.projection).2 s.epi_projection

/-- The finite boundary inclusion is the original kernel inclusion in the
actual cycle representative, through the canonical subobject presentations. -/
theorem nativeBoundaryInclusion_underlyingIso
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaryInclusion E pq k ≫
        (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom =
      (Subobject.underlyingIso
        (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion)).hom ≫
          kernel.ι (nativeStage E pq k).projection := by
  let s := nativeStage E pq k
  letI : Mono s.inclusion := s.mono_inclusion
  let boundary := kernel.ι s.projection ≫ s.inclusion
  let eZ := Subobject.underlyingIso s.inclusion
  let eB := Subobject.underlyingIso boundary
  let b : (Subobject.mk boundary : C) ⟶ (Subobject.mk s.inclusion : C) :=
    nativeBoundaryInclusion E pq k
  have hZ : eZ.hom ≫ s.inclusion = (Subobject.mk s.inclusion).arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk s.inclusion
  have hB : eB.hom ≫ boundary = (Subobject.mk boundary).arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk boundary
  have hIncl : b ≫ (Subobject.mk s.inclusion).arrow = (Subobject.mk boundary).arrow :=
    nativeBoundaryInclusion_arrow E pq k
  apply (cancel_mono s.inclusion).1
  change (b ≫ eZ.hom) ≫ s.inclusion = (eB.hom ≫ kernel.ι s.projection) ≫ s.inclusion
  calc
    _ = b ≫ (eZ.hom ≫ s.inclusion) := Category.assoc _ _ _
    _ = b ≫ (Subobject.mk s.inclusion).arrow := congrArg (fun f => b ≫ f) hZ
    _ = (Subobject.mk boundary).arrow := hIncl
    _ = eB.hom ≫ boundary := hB.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The original finite quotient identifies with the native coimage of its actual stage
projection. -/
def nativeStageQuotientCoimageIso (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeStageQuotient E pq k ≅ Abelian.coimage (nativeStage E pq k).projection :=
  cokernel.mapIso (nativeBoundaryInclusion E pq k)
    (kernel.ι (nativeStage E pq k).projection)
    (Subobject.underlyingIso
      (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion))
    (Subobject.underlyingIso (nativeStage E pq k).inclusion)
    (nativeBoundaryInclusion_underlyingIso E pq k)

/-- The comparison with the coimage commutes with the quotient projection and the coimage
projection. -/
@[reassoc (attr := simp)]
theorem nativeStageQuotientCoimageIso_π
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    cokernel.π (nativeBoundaryInclusion E pq k) ≫
        (nativeStageQuotientCoimageIso E pq k).hom =
      (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫
        Abelian.coimage.π (nativeStage E pq k).projection := by
  exact cokernel.π_desc _ _ _

/-- The actual native finite page is the quotient of its original cycles by its
original boundaries, since its stage projection is epic. -/
def nativeStageQuotientPageIso (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeStageQuotient E pq k ≅ (E.page (r₀ + (k : ℤ)) (by omega)).X pq :=
  nativeStageQuotientCoimageIso E pq k ≪≫
    asIso (Abelian.factorThruCoimage (nativeStage E pq k).projection)

/-- The quotient projection followed by the comparison with the page is the projection from the
cycles to that page. -/
@[reassoc (attr := simp)]
theorem nativeStageQuotientPageIso_π (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    cokernel.π (nativeBoundaryInclusion E pq k) ≫ (nativeStageQuotientPageIso E pq k).hom =
      nativeFinitePageProjection E pq k := by
  let s := nativeStage E pq k
  let quotientπ : (nativeCycles E pq k : C) ⟶ nativeStageQuotient E pq k :=
    cokernel.π (nativeBoundaryInclusion E pq k)
  let e : nativeStageQuotient E pq k ≅ Abelian.coimage s.projection :=
    nativeStageQuotientCoimageIso E pq k
  let factor : Abelian.coimage s.projection ⟶ (E.page (r₀ + (k : ℤ)) (by omega)).X pq :=
    Abelian.factorThruCoimage s.projection
  let cyclesToStage : (nativeCycles E pq k : C) ⟶ s.Z :=
    (Subobject.underlyingIso s.inclusion).hom
  let coimageπ : s.Z ⟶ Abelian.coimage s.projection := Abelian.coimage.π s.projection
  have hπ : quotientπ ≫ e.hom = cyclesToStage ≫ coimageπ :=
    nativeStageQuotientCoimageIso_π E pq k
  have hFactor : coimageπ ≫ factor = s.projection := Abelian.coimage.fac s.projection
  change quotientπ ≫ e.hom ≫ factor = cyclesToStage ≫ s.projection
  calc
    _ = (quotientπ ≫ e.hom) ≫ factor := (Category.assoc _ _ _).symm
    _ = (cyclesToStage ≫ coimageπ) ≫ factor := congrArg (fun f => f ≫ factor) hπ
    _ = cyclesToStage ≫ (coimageπ ≫ factor) := Category.assoc _ _ _
    _ = _ := congrArg (fun f => cyclesToStage ≫ f) hFactor

end CategoryTheory.SpectralSequence
