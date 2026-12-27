/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalScalarFrameInterval

/-!
# Tests for the scalar frame interval
-/

open CategoryTheory
open MathlibExt.DGSource DGHomotopyCategory
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open scoped Simplicial

-- Over the integers, the interval cannot be the zero arrow.
example (R : DGFrame ℤ (oppositeCategory (scalarCategory ℤ))) (r : ScalarFramePoint R) :
    (classical_scalar_frame_interval ℤ R r).arrow ≠ 0 := by
  intro h
  have he := eq_of_heq (classical_scalar_frame_interval ℤ R r).augmentation
  rw [h, map_zero] at he
  exact zero_ne_one (α := ℤ) (he.trans
    (dgId_def ℤ (C := oppositeCategory (scalarCategory ℤ)) (Opposite.op PUnit.unit)))

-- Every other normalized interval gives the same class between the two endpoints.
example (k : Type*) [CommRing k] (R : DGFrame k (oppositeCategory (scalarCategory k)))
    (r : ScalarFramePoint R) (I : ScalarFrameInterval r) :
    (classical_scalar_frame_interval k R r).arrow - I.arrow ∈
      dgBoundaries k (frameEndpoint r 0) (frameEndpoint r 1) := by
  let J := classical_scalar_frame_interval k R r
  have hF : EnrichedFunctor.IsQuasiEquivalence (R.augmentation.app ⦋1⦌) :=
    R.augmentation_weak ⦋1⦌
  apply (homOf_eq_iff k ((mem_dgCycles k).mpr J.closed) ((mem_dgCycles k).mpr I.closed)).mp
  apply (hF.isQuasiFullyFaithful.mapDGHomotopyCategory_map_bijective _ _).injective
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  congr 1
  exact eq_of_heq (J.augmentation.trans I.augmentation.symm)
