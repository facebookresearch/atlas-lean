/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalScalarFramePoint
import MathlibExt.AlgebraicGeometry.ClassicalScalarFrameInterval

/-!
# Tests for the scalar frame point
-/

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open scoped Simplicial

variable (k : Type*) [CommRing k] (R : DGFrame k (oppositeCategory (scalarCategory k)))

-- The chosen point supplies both endpoints of a normalized interval.
example : Nonempty (ScalarFrameInterval (classical_scalar_frame_point k R)) :=
  ⟨classical_scalar_frame_interval k R (classical_scalar_frame_point k R)⟩

-- The identity at the chosen point maps to the scalar unit.
example [Nontrivial k] : dgId k (classical_scalar_frame_point k R).point ≠ 0 := by
  intro h
  let F : R.diagram.obj ⦋0⦌ ⟶ oppositeCategory (scalarCategory k) := R.augmentation.app ⦋0⦌
  have he := F.dgMap_dgId (classical_scalar_frame_point k R).point
  rw [h, map_zero] at he
  exact zero_ne_one (α := k) (he.trans (dgId_def k _))
