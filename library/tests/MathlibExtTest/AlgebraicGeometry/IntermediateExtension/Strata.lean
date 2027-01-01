/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Strata

/-! # The unit for extension by zero of bounded constructible complexes -/

noncomputable section

open CategoryTheory
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves IntermediateExtension

attribute [local instance] HasDerivedCategory.standard

variable {U X : ComplexScheme} [IsComplexVariety U] [IsComplexVariety X]
  (j : U ⟶ X) [IsOpenImmersion j.left] (K : (boundedConstructible U).FullSubcategory)

example : boundedConstructible X ((extension (openEmbedding j)).mapDerivedCategory.obj K.obj) :=
  constructible j K

example : K ≅ (restrict j).obj ((extend j (openEmbedding j) (constructible j)).obj K) :=
  (asIso (boundedAdjunction j (openEmbedding j) (constructible j)).unit).app K
