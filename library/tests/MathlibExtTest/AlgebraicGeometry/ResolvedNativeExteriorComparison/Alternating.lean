/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Alternating

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} (M : SimplicialDRModel R)
    {n m : SimplexCategoryᵒᵖ}

variable [Algebra ℚ k]

example : Function.Injective ((Moore.map (Forms.alternating M)).f (-1)) := by
  have hid := congrArg (fun f => f.f (-1)) (Forms.alternating_project M)
  exact Function.LeftInverse.injective (g := (Moore.map (Forms.project M).val).f (-1))
    (fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hid) x)

example : Moore.map (Forms.project M).val ≫ Moore.map (Forms.alternating M) ≫
    Moore.map (Forms.project M).val = Moore.map (Forms.project M).val := by
  rw [Forms.alternating_project, Category.comp_id]
