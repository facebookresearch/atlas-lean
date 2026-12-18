/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartStageCompatibility

/-! # Identity laws for the actual native infinity restart

The zero finite offset retains the original infinity cycles and their quotient.
The identity equations below characterize the actual constructed restart maps
through the original arithmetic equalities and quotient projections.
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

/-- The actual zero-offset restart is the original identity on infinity cycles,
with the necessary arithmetic object equality displayed. -/
@[simp]
theorem nativeRestartInfinityCyclesMap_zero
    (E : SpectralSequence C c r₀) (pq : κ) :
    nativeRestartInfinityCyclesMap E pq 0 = eqToHom (nativeRestartZeroCyclesEq E pq) := by
  apply (cancel_mono
    ((nativeInfinityCycles
      (E.restrictStart (r₁ := r₀ + (0 : ℕ)) (by omega)) pq).arrow ≫
        (nativeRestartPageXIso E pq 0 0).hom)).1
  simp only [Category.assoc]
  rw [nativeRestartInfinityCyclesMap_finiteProjection, nativeRestartZeroInitialSquare,
    nativeFinitePageProjection_zero]
  change nativeInfinityCyclesToStage E pq 0 ≫ (nativeCycles E pq 0).arrow =
    (nativeInfinityCycles E pq).arrow
  exact Subobject.ofLE_arrow _

/-- The actual zero-offset infinity comparison has the original identity
quotient map, expressed through the arithmetic object equality. -/
@[simp]
theorem nativeInfinityRestrictStartIso_zero_hom
    (E : SpectralSequence C c r₀) (pq : κ) :
    (nativeInfinityRestrictStartIso E pq 0).hom = eqToHom (nativeRestartZeroPageEq E pq) := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  rw [nativeInfinityRestrictStartIso_projection, nativeRestartInfinityCyclesMap_zero,
    nativeRestartZeroProjection]

/-- The constructed zero-offset comparison is exactly the arithmetic identity isomorphism. -/
@[simp]
theorem nativeInfinityRestrictStartIso_zero
    (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityRestrictStartIso E pq 0 = eqToIso (nativeRestartZeroPageEq E pq) := by
  apply Iso.ext
  exact nativeInfinityRestrictStartIso_zero_hom E pq

/-- Zero-offset identity charts retain the naturality square of every native morphism. -/
@[reassoc]
theorem nativeRestartZeroPageEq_naturality {E F : SpectralSequence C c r₀}
    (φ : E ⟶ F) (pq : κ) :
    nativeInfinityMap φ pq ≫ eqToHom (nativeRestartZeroPageEq F pq) =
      eqToHom (nativeRestartZeroPageEq E pq) ≫
        nativeInfinityMap
          (restrictStartMap (r₁ := r₀ + (0 : ℕ)) φ (by omega)) pq := by
  simpa only [nativeInfinityRestrictStartIso_zero_hom] using
    nativeInfinityRestrictStartIso_naturality φ pq 0

end CategoryTheory.SpectralSequence

