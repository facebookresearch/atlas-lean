/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.QuiverRepresentation

/-!
# Tests for representations of a finite quiver

The quiver `0 → 1` with the identity map of `ℚ`, morphisms given by scalars, and a vertex without
arrows carrying an infinite-dimensional space.
-/

namespace MathlibExtTest.RepresentationTheory.QuiverRepresentation

open MathlibExt.AlgebraicGeometry.QuiverGIT (FiniteQuiver)
open MathlibExt.RepresentationTheory

/-- The quiver `0 → 1` with a single arrow. -/
abbrev arrowQuiver : FiniteQuiver where
  Vertex := Fin 2
  Arrow := Unit
  source _ := 0
  target _ := 1

/-- The representation `ℚ → ℚ` of `0 → 1` by the identity map. -/
abbrev identityRep : QuiverRepresentation.{0, 0} arrowQuiver ℚ where
  space _ := ℚ
  map _ := LinearMap.id

/-- Multiplication by a rational number `c` at both vertices is a morphism. -/
abbrev scale (c : ℚ) : QuiverRepresentation.Hom identityRep identityRep where
  app _ := c • LinearMap.id
  comm _ := by
    ext
    simp

example : (scale 2).IsIso := by
  rw [QuiverRepresentation.Hom.isIso_iff]
  intro i
  refine ⟨fun x y h => ?_, fun y => ⟨y / 2, ?_⟩⟩
  · simpa using h
  · change (2 : ℚ) • (y / 2 : ℚ) = y
    rw [smul_eq_mul]
    ring

-- The zero maps commute with the arrow, but they are not bijective.
example : ¬ (scale 0).IsIso := by
  rw [QuiverRepresentation.Hom.isIso_iff]
  intro h
  have h1 : (scale 0).app 0 1 = (scale 0).app 0 0 := by simp
  exact one_ne_zero ((h 0).injective h1)

-- Multiplication by `1 / 2` is the inverse of multiplication by `2`.
example : (scale 2).IsIso := by
  rw [QuiverRepresentation.Hom.isIso_iff_exists_inverse]
  refine ⟨scale (1 / 2), fun i => ?_, fun i => ?_⟩ <;>
  · ext
    simp

-- Two morphisms with the same linear maps are equal.
example : scale (1 + 1) = scale 2 :=
  QuiverRepresentation.Hom.ext (funext fun _ => by norm_num)

/-- One vertex and no arrows. -/
abbrev pointQuiver : FiniteQuiver where
  Vertex := Unit
  Arrow := Empty
  source := Empty.elim
  target := Empty.elim

/-- An infinite-dimensional space at the only vertex. -/
noncomputable abbrev freeRep : QuiverRepresentation.{0, 0} pointQuiver ℚ where
  space _ := ℕ →₀ ℚ
  map h := h.elim

example : ¬ FiniteDimensional ℚ (freeRep.space ()) := by
  change ¬ FiniteDimensional ℚ (ℕ →₀ ℚ)
  intro h
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

-- Without arrows, every family of linear maps is a morphism.
example (f : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) : QuiverRepresentation.Hom freeRep freeRep where
  app _ := f
  comm h := h.elim

end MathlibExtTest.RepresentationTheory.QuiverRepresentation
