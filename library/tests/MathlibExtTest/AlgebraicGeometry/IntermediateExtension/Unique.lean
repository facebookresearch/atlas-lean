/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Unique

/-! # Uniqueness for two independently supplied intermediate extensions -/

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves IntersectionComplexes

attribute [local instance] HasDerivedCategory.standard

variable {U X : ComplexScheme} [IsComplexVariety U] [IsComplexVariety X]
  [PerverseSheafTheory U] [PerverseSheafTheory X]
  (j : U ⟶ X) [IsOpenImmersion j.left] (J J' : IntermediateExtensionData j)

example : Nonempty (J.functor ≅ J'.functor) :=
  WantedExt.AlgebraicGeometry.IntersectionComplexesWanted.intermediateExtension_unique j J J'

example (P : PerverseSheaf U) : Nonempty (J.functor.obj P ≅ J'.functor.obj P) := by
  obtain ⟨e⟩ :=
    WantedExt.AlgebraicGeometry.IntersectionComplexesWanted.intermediateExtension_unique j J J'
  exact ⟨e.app P⟩
