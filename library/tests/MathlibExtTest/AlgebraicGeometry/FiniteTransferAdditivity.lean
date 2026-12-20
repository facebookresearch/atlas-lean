/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FiniteTransferAdditivity

/-! # Tests for additivity of finite correspondences -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

namespace MathlibExtTest.AlgebraicGeometry.FiniteTransferAdditivity

variable (k : Type) [Field k] (D : CompositionSystem k) (G : GraphSystem k)
  [CorrespondenceLaws D G]

-- An ordinary importer can obtain both composition laws through the installed hom groups.
example (U X Y : CorrespondenceObject D G) (a a' : U ⟶ X) (b b' : X ⟶ Y) :
    letI := finite_correspondence_additivity k D G
    ((a + a') ≫ b = a ≫ b + a' ≫ b) ∧ (a ≫ (b + b') = a ≫ b + a ≫ b') := by
  let _ := finite_correspondence_additivity k D G
  exact ⟨Preadditive.add_comp U X Y a a' b, Preadditive.comp_add U X Y a b b'⟩

-- The cycle generating a support has coefficient 1; negating it as a morphism gives −1.
example (U X : CorrespondenceObject D G) (z : Generator U.scheme X.scheme) :
    letI := finite_correspondence_additivity k D G
    (show Cycles U.scheme X.scheme from -(generatorCycle z : U ⟶ X)) z = -1 := by
  change (-(generatorCycle z : Cycles U.scheme X.scheme)) z = -1
  simp [generatorCycle]

-- Addition takes place on actual cycle coefficients, even at a different support.
example (U X : CorrespondenceObject D G) (z w : Generator U.scheme X.scheme) (hw : w ≠ z) :
    letI := finite_correspondence_additivity k D G
    (show Cycles U.scheme X.scheme from (generatorCycle z : U ⟶ X) + generatorCycle z) w = 0 := by
  change ((generatorCycle z : Cycles U.scheme X.scheme) + generatorCycle z) w = 0
  simp [generatorCycle, hw]

end MathlibExtTest.AlgebraicGeometry.FiniteTransferAdditivity
