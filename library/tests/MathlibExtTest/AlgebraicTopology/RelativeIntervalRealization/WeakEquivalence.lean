/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.WeakEquivalence

open CategoryTheory SSet
open scoped Simplicial
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

-- The realized criterion also covers an empty simplicial set.
example (X : SSet) : WeakEquivalence (𝟙 X) := by
  apply IntervalRealization.weak_of_retraction _ (𝟙 X) (Category.id_comp _)
    (CartesianMonoidalCategory.fst X Δ[1])
  · rw [ι₀_fst, Category.id_comp]
  · exact ι₁_fst _
