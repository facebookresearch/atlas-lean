/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Cover
import MathlibExt.AlgebraicGeometry.IntermediateExtension.Restriction

/-! # A span over a comparison of restrictions of perverse sheaves -/

open CategoryTheory
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open PerverseSheaves IntermediateExtension

attribute [local instance] HasDerivedCategory.standard

variable {U X : ComplexScheme} [IsComplexVariety U] [IsComplexVariety X]
  [PerverseSheafTheory U] [PerverseSheafTheory X] (j : U ⟶ X) [IsOpenImmersion j.left]

example (A B : PerverseSheaf X) :
    let R := onHeart (perverseTStructure X) (perverseTStructure U) (restrict j)
    ∀ b : R.obj A ⟶ R.obj B, ∃ (P : PerverseSheaf X) (p : P ⟶ A) (q : P ⟶ B),
      IsIso (R.map p) ∧ R.map p ≫ b = R.map q :=
  commonSource _ _ _ (boundedAdjunction j (openEmbedding j) (constructible j)) A B
