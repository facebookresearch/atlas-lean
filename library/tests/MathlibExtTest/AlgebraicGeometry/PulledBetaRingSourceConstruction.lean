/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PulledBetaRingSourceConstruction

/-!
# Section values of the inverse-image β-ring

Start with a β-ring source for `R` on `X` and a continuous map `f : Y ⟶ X`. On both spaces assume
sheafification for presheaves of complex vector spaces and the compact-sheaf and ind-sheaf contexts.
The tests check that the constructed unit sends each scalar to the pulled-back constant and that
multiplication on pure tensor sections is multiplication in the inverse-image ring.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonObj Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open CompactSupportIndSheaves NativeIndDifferentialContexts PulledBetaRingModels
open IndSheafMonoidalModels BetaDifferentialRingModels
open WantedExt.AlgebraicGeometry.ProjectiveProductSourceRequests

variable {X Y : TopCat.{0}} (f : Y ⟶ X) (R : TopCat.Sheaf RingCat.{0} X)
  [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)] [CompactSheafSource ℂ X]
  [IndSpaceSource X] [BetaRingSource X R]
  [HasSheafify (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)] [CompactSheafSource ℂ Y]
  [IndSpaceSource Y]

private local instance pulledSource : BetaRingSource Y (pullbackRing f R) :=
  (actual_pulled_beta_ring f R).source

private abbrev coeff := ringCoefficientSheaf Y (pullbackRing f R) (pulledSource f R).coefficient

private local instance pulledMonoid : MonObj (coeff f R) := (pulledSource f R).monoid.monoid

example (V : Opens Y) (c : ℂ) : (η[coeff f R]).hom.app (op V) (sourceUnitSection ℂ Y V c) =
    pullbackConstant f R c V :=
  ((pulledSource f R).monoid.unitValue V c).trans ((actual_pulled_beta_ring f R).constants V c)

example (V : Opens Y) (a b : (pullbackRing f R).obj.obj (op V)) :
    (μ[coeff f R]).hom.app (op V) (sourceTensorSection ℂ Y (coeff f R) (coeff f R) V a b) = a * b :=
  (pulledSource f R).monoid.multiplyValue V a b
