/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalCoefficientFamilyMapIsIso

/-!
# Tests for the classical coefficient family map isomorphism

The coefficient family maps identify the derived inverse images of a family with its coefficient
changes. For two composable maps of ordinary algebras, the iterated derived inverse image is
identified with the iterated coefficient change.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open scoped Simplicial

universe u

variable (k : Type u) [CommRing k]
  (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
  (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
  (P : StrictPerfectSystem N S) (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
  (L : EtalePullbackSystem O) (Z : OrdinaryComplexSourceSystem r P O L) (D : CoefficientMapSystem Z)

/-- The coefficient family map can be inverted. -/
example (A B : CommAlgCat.{u} k) (f : A ⟶ B) (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
    ∃ g, coefficientFamilyMap D f E ≫ g = 𝟙 _ ∧ g ≫ coefficientFamilyMap D f E = 𝟙 _ :=
  (classical_coefficient_family_map_isIso k N S R r P O L Z D A B f E).out

/-- Two successive coefficient changes agree with two successive derived inverse images. -/
example (A B C : CommAlgCat.{u} k) (f : A ⟶ B) (g : B ⟶ C)
    (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
    IsIso ((etaleDerivedPullback (L.derived (Spec.map (CommRingCat.ofHom g.hom.toRingHom)))).map
        (coefficientFamilyMap D f E) ≫
      coefficientFamilyMap D g (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)) := by
  have := classical_coefficient_family_map_isIso k N S R r P O L Z D A B f E
  have := classical_coefficient_family_map_isIso k N S R r P O L Z D B C g
    (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)
  infer_instance
