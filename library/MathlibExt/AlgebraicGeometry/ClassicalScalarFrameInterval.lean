/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

/-!
# The scalar frame interval

For a point of a scalar DG frame, the two cosimplicial endpoints admit a closed
arrow of degree zero mapping to the scalar identity under the augmentation.
-/

open CategoryTheory Opposite
open MathlibExt.DGSource DGHomotopyCategory
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open scoped Simplicial

universe u

public noncomputable section

/-- Construct the actual closed interval arrow whose scalar augmentation is the identity. -/
def classical_scalar_frame_interval (k : Type u) [CommRing k]
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R) :
  ScalarFrameInterval r := by
  apply Classical.choice
  let F : R.diagram.obj ⦋1⦌ ⟶ oppositeCategory (scalarCategory k) := R.augmentation.app ⦋1⦌
  have hF : EnrichedFunctor.IsQuasiEquivalence F := R.augmentation_weak ⦋1⦌
  let X := frameEndpoint r 0
  let Y := frameEndpoint r 1
  -- All scalar Hom complexes are definitionally the same tensor unit.
  let e : DGHom k 0 (F.obj X) (F.obj Y) :=
    dgId k (C := oppositeCategory (scalarCategory k)) (op PUnit.unit)
  have he : e ∈ dgCycles k (F.obj X) (F.obj Y) := (mem_dgCycles k).mpr rfl
  obtain ⟨a, ha⟩ := (hF.isQuasiFullyFaithful.mapDGHomotopyCategory_map_bijective
    (of k X) (of k Y)).surjective (homOf k e he)
  obtain ⟨f, hf, rfl⟩ := exists_homOf_eq k a
  refine ⟨⟨f, (mem_dgCycles k).mp hf, ?_⟩⟩
  -- The scalar differential is zero, so equality of classes gives equality of arrows.
  have h := (F.mapDGHomotopyCategory_map_homOf f hf).symm.trans ha
  obtain ⟨b, hb⟩ := (mem_dgBoundaries k).mp ((homOf_eq_iff k _ _).mp h)
  have hz : dgDifferential k (-1) b = 0 := rfl
  exact heq_of_eq (sub_eq_zero.mp (hb.symm.trans hz))
