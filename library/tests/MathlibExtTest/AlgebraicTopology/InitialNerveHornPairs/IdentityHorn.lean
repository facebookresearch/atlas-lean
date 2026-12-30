/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.IdentityHorn

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open scoped Simplicial

-- The lowest allowed dimension, with no condition on the other edge.
example {E : SSet.{0}} [Quasicategory E] (x : E _⦋0⦌)
    (a : (Λ[2, 0] : SSet.{0}) ⟶ E) (h : horn₂₀.ι₀₁ ≫ a = SSet.const x) :
    ∃ f : Δ[2] ⟶ E, Λ[2, 0].ι ≫ f = a := by
  apply fill_identity_horn a horn₂₀.ι₀₁ _ x h
  rw [horn₂₀.ι₀₁, horn.ι_ι]
  unfold firstEdge
  change stdSimplex.map (SimplexCategory.δ 2) = _
  congr 1
  ext i
  fin_cases i <;> rfl
