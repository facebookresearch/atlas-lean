/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.FullCocartesianRestriction

/-!
# Restricting a cocartesian fibration to no vertices
-/

open CategoryTheory Opposite
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open MathlibExt.AlgebraicTopology.FullCocartesianRestriction
open scoped Simplicial

universe u

example {X B : SSet.{u}} (p : X ⟶ B) (h : CocartesianFibration p) :
    CocartesianFibration ((X.fullEnhancedSubcategory (fun _ => False)).ι ≫ p) :=
  restrictFibration _ h (fun _ _ h => h.elim)
