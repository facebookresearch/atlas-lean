/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartIdentity

/-! # Composition of the actual native infinity restart

Two finite starting-page changes compose through the original finite stage
projection. The resulting cycle map and genuine infinity quotient map agree
with the direct summed-offset restart. The final equality of target objects
only associates the original finite offsets.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The two original infinity-cycle restart maps compose to the summed-offset map. -/
@[reassoc]
theorem nativeRestartInfinityCyclesMap_trans
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    nativeRestartInfinityCyclesMap E pq N ≫
        nativeRestartInfinityCyclesMap
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M ≫
            eqToHom (nativeRestartAddCyclesEq E pq N M) =
      nativeRestartInfinityCyclesMap E pq (N + M) := by
  apply (cancel_mono
    ((nativeInfinityCycles
      (E.restrictStart (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega)) pq).arrow ≫
        (nativeRestartPageXIso E pq (N + M) 0).hom)).1
  simp only [Category.assoc]
  rw [nativeRestartAddInitialSquare,
    nativeRestartInfinityCyclesMap_finiteProjection_assoc,
    nativeRestartInfinityCyclesMap_finiteProjection]
  exact nativeRestartInfinityCyclesMap_laterProjection E pq N M

/-- The actual constructed infinity quotient maps compose through the same original
cycle map and the arithmetic equality of their final target objects. -/
@[reassoc]
theorem nativeInfinityRestrictStartIso_trans_hom
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
            eqToHom (nativeRestartAddPageEq E pq N M) =
      (nativeInfinityRestrictStartIso E pq (N + M)).hom := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  simp only [Category.assoc, nativeInfinityRestrictStartIso_projection_assoc,
    nativeInfinityRestrictStartIso_projection]
  rw [← nativeRestartAddProjection, nativeRestartInfinityCyclesMap_trans_assoc]

/-- Successive actual infinity restart isomorphisms are the direct summed-offset isomorphism. -/
theorem nativeInfinityRestrictStartIso_trans
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    nativeInfinityRestrictStartIso E pq N ≪≫
        nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M ≪≫
            eqToIso (nativeRestartAddPageEq E pq N M) =
      nativeInfinityRestrictStartIso E pq (N + M) := by
  apply Iso.ext
  simpa only [Iso.trans_hom] using nativeInfinityRestrictStartIso_trans_hom E pq N M

/-- The original inverse reader composes in reverse order through the two actual restarts. -/
@[reassoc]
theorem nativeInfinityRestrictStartIso_trans_inv
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    (nativeInfinityRestrictStartIso E pq (N + M)).inv =
      eqToHom (nativeRestartAddPageEq E pq N M).symm ≫
        (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).inv ≫
            (nativeInfinityRestrictStartIso E pq N).inv := by
  simpa only [Iso.trans_inv] using
    (congrArg Iso.inv (nativeInfinityRestrictStartIso_trans E pq N M)).symm

/-- Inverse infinity restart readers preserve every original native spectral-sequence morphism. -/
@[reassoc]
theorem nativeInfinityRestrictStartIso_inv_naturality
    {E F : SpectralSequence C c r₀} (φ : E ⟶ F) (pq : κ) (N : ℕ) :
    nativeInfinityMap
      (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)) pq ≫
        (nativeInfinityRestrictStartIso F pq N).inv =
      (nativeInfinityRestrictStartIso E pq N).inv ≫ nativeInfinityMap φ pq := by
  apply (cancel_mono (nativeInfinityRestrictStartIso F pq N).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, nativeInfinityRestrictStartIso_naturality, Iso.inv_hom_id_assoc]

/-- The complete two-restart comparison square is natural for arbitrary native morphisms. -/
@[reassoc]
theorem nativeInfinityRestrictStartIso_trans_naturality
    {E F : SpectralSequence C c r₀} (φ : E ⟶ F) (pq : κ) (N M : ℕ) :
    nativeInfinityMap φ pq ≫
        (nativeInfinityRestrictStartIso F pq N).hom ≫
          (nativeInfinityRestrictStartIso
            (F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
              eqToHom (nativeRestartAddPageEq F pq N M) =
      (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
            eqToHom (nativeRestartAddPageEq E pq N M) ≫
              nativeInfinityMap
                (restrictStartMap (r₁ := r₀ + ((N + M : ℕ) : ℤ)) φ (by omega)) pq := by
  rw [nativeInfinityRestrictStartIso_trans_hom,
    nativeInfinityRestrictStartIso_trans_hom_assoc,
    nativeInfinityRestrictStartIso_naturality]

end CategoryTheory.SpectralSequence

