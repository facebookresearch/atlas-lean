/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricTestEnvelope

/-! The extension recovers every original lifted test map with coefficient one. -/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory AlgebraicGeometry HomologicalComplex
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients
open MathlibExt.AlgebraicGeometry.GeometricTestEnvelope

universe u

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k} {X : SourceSpace.{u}} [SiteSource X]
  (π : X.sheaf ⟶ represented.obj (Spec (ordinaryRing A)))
  (S : ScalarLinearitySource k
    (π ≫ represented.map (Spec.map (CommRingCat.ofHom (algebraMap k A)))))

variable (L : CochainLiftModel k) {C : DGCat k} {N : ShuffleAlgebraFunctor k}
  (K : OrdinaryCoefficientSource N A)
  (F : EnrichedFunctor (Cochains (LargeScalar k)) (liftedDGCategory L C) (geometricDG S))

local notation "D" => coefficientCategory N (ordinaryAlgebras.obj A)

example (x : C × D) (y : C) {n : ℤ} (a : DGHom k n x.1 y) :
    (extend π S L K F).dgMap n (X := ULift.up x) (Y := ULift.up (y, x.2))
      (ULift.up (dgTensorHom k (X := x) (Y := (y, x.2)) a (dgId k x.2) (add_zero n))) =
      F.dgMap n (X := ULift.up x.1) (Y := ULift.up y) (ULift.up a) := by
  rw [extend_pure, degreeZero_id, chartAction_one, dgComp_dgId]
