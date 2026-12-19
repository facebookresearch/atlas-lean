/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartArithmetic

/-! # Infinity-cycle compatibility with the original finite restart comparisons

The original infinity cycles map to every finite cycle object. Their maps
through a finite restart agree with the already constructed pullback comparison
of the original finite stages. This compatibility retains the native stage
projections and is the finite reader needed for successive infinity restarts.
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

/-- At stage zero, the actual finite projection is the original cycle-subobject arrow. -/
@[simp]
theorem nativeFinitePageProjection_zero (E : SpectralSequence C c r₀) (pq : κ) :
    nativeFinitePageProjection E pq 0 = (nativeCycles E pq 0).arrow := by
  simpa only [nativeFinitePageProjection, nativeCycles, nativeStage, Category.comp_id] using
    Subobject.underlyingIso_hom_comp_eq_mk (nativeStage E pq 0).inclusion

/-- The original infinity-to-finite map has the original initial-page inclusion
after the native finite-stage coordinate isomorphism. -/
@[reassoc (attr := simp)]
theorem nativeInfinityCyclesToNativeStage_inclusion
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeInfinityCyclesToStage E pq k ≫
        (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫
          (nativeStage E pq k).inclusion =
      (nativeInfinityCycles E pq).arrow := by
  rw [Subobject.underlyingIso_hom_comp_eq_mk]
  change nativeInfinityCyclesToStage E pq k ≫ (nativeCycles E pq k).arrow = _
  exact Subobject.ofLE_arrow _

/-- The original infinity-cycle map to a later stage drops to its original map
to stage `N`, through the native finite-stage drop. -/
@[reassoc]
theorem nativeInfinityCyclesToNativeStage_drop
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    nativeInfinityCyclesToStage E pq (N + M) ≫
        (Subobject.underlyingIso (nativeStage E pq (N + M)).inclusion).hom ≫
          nativeRestartStageDrop E pq N M =
      nativeInfinityCyclesToStage E pq N ≫
        (Subobject.underlyingIso (nativeStage E pq N).inclusion).hom := by
  apply (cancel_mono (nativeStage E pq N).inclusion).1
  simp only [Category.assoc, nativeRestartStageDrop_inclusion,
    nativeInfinityCyclesToNativeStage_inclusion]

/-- The actual infinity-cycle restart map agrees at every finite stage with
the original, earned pullback comparison of those native finite stages. -/
@[reassoc]
theorem nativeRestartInfinityCyclesMap_toStage
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    nativeRestartInfinityCyclesMap E pq N ≫
        nativeInfinityCyclesToStage
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M ≫
            (Subobject.underlyingIso
              (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))
                pq M).inclusion).hom =
      nativeInfinityCyclesToStage E pq (N + M) ≫
        (Subobject.underlyingIso (nativeStage E pq (N + M)).inclusion).hom ≫
          (nativeRestartStageComparison E pq N M).hom := by
  apply (cancel_mono
    ((nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))
      pq M).inclusion ≫ (nativeRestartPageXIso E pq N 0).hom)).1
  simp only [Category.assoc, nativeInfinityCyclesToNativeStage_inclusion_assoc]
  rw [nativeRestartInfinityCyclesMap_finiteProjection, nativeRestartStageComparison_inclusion]
  change nativeInfinityCyclesToStage E pq N ≫
      (Subobject.underlyingIso (nativeStage E pq N).inclusion).hom ≫
        (nativeStage E pq N).projection =
    nativeInfinityCyclesToStage E pq (N + M) ≫
      (Subobject.underlyingIso (nativeStage E pq (N + M)).inclusion).hom ≫
        nativeRestartStageDrop E pq N M ≫ (nativeStage E pq N).projection
  rw [nativeInfinityCyclesToNativeStage_drop_assoc]

/-- Reading the restarted infinity cycles on an original later page gives
the same original finite projection of the original infinity cycles. -/
@[reassoc]
theorem nativeRestartInfinityCyclesMap_laterProjection
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    nativeRestartInfinityCyclesMap E pq N ≫
        nativeInfinityCyclesToStage
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M ≫
            nativeFinitePageProjection
              (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M ≫
                (nativeRestartPageXIso E pq N M).hom =
      nativeInfinityCyclesToStage E pq (N + M) ≫
        nativeFinitePageProjection E pq (N + M) := by
  change nativeRestartInfinityCyclesMap E pq N ≫
      nativeInfinityCyclesToStage
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M ≫
          (Subobject.underlyingIso
            (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))
              pq M).inclusion).hom ≫
            (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))
              pq M).projection ≫ (nativeRestartPageXIso E pq N M).hom =
    nativeInfinityCyclesToStage E pq (N + M) ≫
      (Subobject.underlyingIso (nativeStage E pq (N + M)).inclusion).hom ≫
        (nativeStage E pq (N + M)).projection
  rw [nativeRestartInfinityCyclesMap_toStage_assoc,
    (nativeRestartStageComparison E pq N M).projection_comm]

end CategoryTheory.SpectralSequence

