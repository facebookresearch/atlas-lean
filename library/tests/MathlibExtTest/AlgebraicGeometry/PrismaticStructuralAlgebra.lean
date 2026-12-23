/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PrismaticStructuralAlgebra

open CategoryTheory
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PadicFormalSchemes
open MathlibExt.AlgebraicGeometry.RelativePrismaticSite
open WantedExt.AlgebraicGeometry.PrismaticAlgebraModels

-- Multiplying two augmented prism sections gives the sheafification of their product.
example (p : ℕ) [Fact p.Prime] (P : Prism.{0} p) (X : FormalScheme p P.ring P.ideal)
    (U : (Obj p P X)ᵒᵖ) (x y : U.unop.prism.ring) :
    let O := structuralAlgebra p P X
    let a := (O.augmentation.app U).hom
    (O.moduleIso.hom.hom.app U).hom (a (ULift.up x) * a (ULift.up y)) =
      ((toSheafify (topology p P X) (structurePresheaf p P X)).app U).hom (ULift.up (x * y)) := by
  intro O a
  refine (congrArg (O.moduleIso.hom.hom.app U).hom
    (map_mul a (ULift.up x) (ULift.up y)).symm).trans ?_
  exact congrArg (fun f ↦ (f.app U).hom (ULift.up (x * y))) O.unit_square
