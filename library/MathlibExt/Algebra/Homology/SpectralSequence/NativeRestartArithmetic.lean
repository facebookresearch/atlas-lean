/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.RestrictStartCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartNaturality

/-! # Arithmetic charts for zero and successive native restarts

The objects below are the original cycle intersections and boundary quotients.
Their equalities only normalize a zero offset or the association of two finite
offsets. The projection and initial-page equations retain the original native
maps; no comparison of homology with a limit is used.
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

/-- Equal finite offsets identify the original restarted cycle objects. -/
theorem nativeRestartOffsetCyclesEq (E : SpectralSequence C c r₀) (pq : κ)
    {N M : ℕ} (h : N = M) :
    (nativeInfinityCycles
      (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq : C) =
      (nativeInfinityCycles
        (E.restrictStart (r₁ := r₀ + (M : ℤ)) (by omega)) pq : C) := by
  cases h
  rfl

/-- Equal finite offsets identify the original restarted infinity quotients. -/
theorem nativeRestartOffsetPageEq (E : SpectralSequence C c r₀) (pq : κ)
    {N M : ℕ} (h : N = M) :
    nativeInfinityPage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq =
      nativeInfinityPage (E.restrictStart (r₁ := r₀ + (M : ℤ)) (by omega)) pq := by
  cases h
  rfl

/-- The cycle object of the zero restart is the original cycle object. -/
theorem nativeRestartZeroCyclesEq (E : SpectralSequence C c r₀) (pq : κ) :
    (nativeInfinityCycles E pq : C) =
      (nativeInfinityCycles
        (E.restrictStart (r₁ := r₀ + (0 : ℕ)) (by omega)) pq : C) := by
  simp only [Nat.cast_zero, add_zero, restrictStart_self]

/-- The genuine infinity quotient of the zero restart is the original quotient. -/
theorem nativeRestartZeroPageEq (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityPage E pq =
      nativeInfinityPage (E.restrictStart (r₁ := r₀ + (0 : ℕ)) (by omega)) pq := by
  simp only [Nat.cast_zero, add_zero, restrictStart_self]

/-- The zero-offset cycle equality retains the original quotient projection. -/
@[reassoc]
theorem nativeRestartZeroProjection (E : SpectralSequence C c r₀) (pq : κ) :
    eqToHom (nativeRestartZeroCyclesEq E pq) ≫
        nativeInfinityPageProjection
          (E.restrictStart (r₁ := r₀ + (0 : ℕ)) (by omega)) pq =
      nativeInfinityPageProjection E pq ≫ eqToHom (nativeRestartZeroPageEq E pq) := by
  simp only [Nat.cast_zero, add_zero, restrictStart_self, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The original initial-page arrow is unchanged by the zero-offset arithmetic chart. -/
@[reassoc]
theorem nativeRestartZeroInitialSquare (E : SpectralSequence C c r₀) (pq : κ) :
    eqToHom (nativeRestartZeroCyclesEq E pq) ≫
        (nativeInfinityCycles
          (E.restrictStart (r₁ := r₀ + (0 : ℕ)) (by omega)) pq).arrow ≫
            (nativeRestartPageXIso E pq 0 0).hom =
      (nativeInfinityCycles E pq).arrow := by
  simp only [Nat.cast_zero, add_zero, restrictStart_self, nativeRestartPageXIso,
    pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- Successive finite offsets give the same cycle object as their sum. -/
theorem nativeRestartAddCyclesEq (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    (nativeInfinityCycles
      ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
        (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq : C) =
      (nativeInfinityCycles
        (E.restrictStart (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega)) pq : C) := by
  simp only [Nat.cast_add, add_assoc, restrictStart_trans]

/-- Successive finite offsets give the same genuine infinity quotient as their sum. -/
theorem nativeRestartAddPageEq (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    nativeInfinityPage
      ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
        (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq =
      nativeInfinityPage
        (E.restrictStart (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega)) pq := by
  simp only [Nat.cast_add, add_assoc, restrictStart_trans]

/-- Association of the finite offsets preserves the actual quotient projection. -/
@[reassoc]
theorem nativeRestartAddProjection (E : SpectralSequence C c r₀)
    (pq : κ) (N M : ℕ) :
    eqToHom (nativeRestartAddCyclesEq E pq N M) ≫
        nativeInfinityPageProjection
          (E.restrictStart (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega)) pq =
      nativeInfinityPageProjection
        ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
          (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq ≫
            eqToHom (nativeRestartAddPageEq E pq N M) := by
  simp only [Nat.cast_add, add_assoc, restrictStart_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The two original arithmetic page charts compose to the summed-offset chart. -/
@[reassoc]
theorem nativeRestartAddInitialSquare (E : SpectralSequence C c r₀)
    (pq : κ) (N M : ℕ) :
    eqToHom (nativeRestartAddCyclesEq E pq N M) ≫
        (nativeInfinityCycles
          (E.restrictStart (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega)) pq).arrow ≫
            (nativeRestartPageXIso E pq (N + M) 0).hom =
      (nativeInfinityCycles
        ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
          (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq).arrow ≫
            (nativeRestartPageXIso
              (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M 0).hom ≫
                (nativeRestartPageXIso E pq N M).hom := by
  simp only [Nat.add_zero, Nat.cast_zero, Nat.cast_add, add_zero, add_assoc,
    restrictStart_trans, nativeRestartPageXIso, pageXIsoOfEq, eqToIso_refl,
    Iso.refl_hom, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The arithmetic cycle equality is natural for every original native morphism. -/
@[reassoc]
theorem nativeRestartAddCyclesEq_naturality {E F : SpectralSequence C c r₀}
    (φ : E ⟶ F) (pq : κ) (N M : ℕ) :
    nativeInfinityCyclesMap
      (restrictStartMap
        (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega))
        (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq ≫
          eqToHom (nativeRestartAddCyclesEq F pq N M) =
      eqToHom (nativeRestartAddCyclesEq E pq N M) ≫
        nativeInfinityCyclesMap
          (restrictStartMap (r₁ := r₀ + ((N + M : ℕ) : ℤ)) φ (by omega)) pq := by
  simp only [Nat.cast_add, add_assoc, restrictStartMap_trans, restrictStart_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The arithmetic quotient equality is natural for noninvertible native morphisms too. -/
@[reassoc]
theorem nativeRestartAddPageEq_naturality {E F : SpectralSequence C c r₀}
    (φ : E ⟶ F) (pq : κ) (N M : ℕ) :
    nativeInfinityMap
      (restrictStartMap
        (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega))
        (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq ≫
          eqToHom (nativeRestartAddPageEq F pq N M) =
      eqToHom (nativeRestartAddPageEq E pq N M) ≫
        nativeInfinityMap
          (restrictStartMap (r₁ := r₀ + ((N + M : ℕ) : ℤ)) φ (by omega)) pq := by
  simp only [Nat.cast_add, add_assoc, restrictStartMap_trans, restrictStart_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

end CategoryTheory.SpectralSequence

