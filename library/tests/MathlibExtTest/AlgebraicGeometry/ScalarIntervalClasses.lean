/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ScalarIntervalClasses

open CategoryTheory Opposite
open MathlibExt.DGSource DGHomotopyCategory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k] {R : DGFrame k (oppositeCategory (scalarCategory k))}
  {r : ScalarFramePoint R} {I : ScalarFrameInterval r}
  {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N} {P : StrictPerfectSystem N S}
  {A : CommAlgCat.{u} k} (F : ScalarFrameEdgeMaps I P A)
  {x y z : ((underivedModuliFunctor R P).obj A) _⦋0⦌}

example (e : SSet.Edge x y) : IsIso (homOf k (F.map e) ((mem_dgCycles k).mpr (F.closed e))) :=
  F.isIso_edgeClass e

example {e : SSet.Edge x y} {f : SSet.Edge y z} {g : SSet.Edge x z}
    (t : e.CompStruct f g) : F.edgeClass e ≫ F.edgeClass f = F.edgeClass g :=
  F.edgeClass_comp t
