/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels

/-!
# A point of the scalar frame

The degree-zero augmentation is a quasi-equivalence. Its essential surjectivity
provides a frame object over the unique object of the opposite scalar category.
-/

open CategoryTheory Opposite
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open scoped Simplicial

universe u

/-- Choose an actual point of the scalar-category Reedy frame. -/
public noncomputable def classical_scalar_frame_point (k : Type u) [CommRing k]
    (R : DGFrame k (oppositeCategory (scalarCategory k))) : ScalarFramePoint R := by
  let F : R.diagram.obj ⦋0⦌ ⟶ oppositeCategory (scalarCategory k) := R.augmentation.app ⦋0⦌
  have hF : EnrichedFunctor.IsQuasiEquivalence F := R.augmentation_weak ⦋0⦌
  exact ⟨(hF.essentiallySurjective (op PUnit.unit)).choose⟩
