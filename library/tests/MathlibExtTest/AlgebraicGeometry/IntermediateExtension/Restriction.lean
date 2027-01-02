/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Restriction

/-! # Open restriction carries perverse objects to perverse objects -/

open CategoryTheory
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open PerverseSheaves IntersectionComplexes IntermediateExtension

attribute [local instance] HasDerivedCategory.standard

variable {U X : ComplexScheme} [IsComplexVariety U] [IsComplexVariety X]
  [PerverseSheafTheory U] [PerverseSheafTheory X] (j : U ⟶ X) [IsOpenImmersion j.left]

example (A : PerverseSheaf X) :
    ∃ B : PerverseSheaf U, (perverseAmbient U).obj B = (perverseRestriction j).obj A :=
  ⟨(onHeart (perverseTStructure X) (perverseTStructure U) (restrict j)).obj A, rfl⟩

example {A B : PerverseSheaf X} (f : A ⟶ B) [Mono f] :
    Mono ((onHeart (perverseTStructure X) (perverseTStructure U) (restrict j)).map f) :=
  inferInstance
