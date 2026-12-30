/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedGlobalTensorModels

open CategoryTheory
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k}
    {S : AffineScalarSystem N} {M : AffineModuleFibration N S}
    {U : RegularUnitSystem M} {X : Prestack k} {G : QCohEnhancement M U X}
    {T : TensorFibrationModel M} {F : TensorSectionModel M T X}

/-- The braiding used by existing clients is the one that satisfies symmetry. -/
example (H : MonoidalEnhancement G F) :
    letI := H.monoidal
    H.braided = H.symmetric.toBraidedCategory := by
  rfl

/-- Swapping the factors in reverse order gives a two-sided inverse. -/
example (H : MonoidalEnhancement G F) (E K : G.category) : IsIso (symmetry H E K) :=
  ⟨⟨symmetry H K E, symmetry_comp_symmetry H E K, symmetry_comp_symmetry H K E⟩⟩
