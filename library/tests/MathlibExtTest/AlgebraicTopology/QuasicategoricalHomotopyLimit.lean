/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.QuasicategoricalHomotopyLimit

open CategoryTheory Limits
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted
open scoped Simplicial

universe u v w

variable {J : Type v} [Category.{w} J] (D : J ⥤ SSet.{max u v w})
  (R : CategoricalDiagramReplacement.{u, v, w} D)

-- The result applies to the ordinary limit with independent universe levels for the index.
example : SSet.Quasicategory (limit R.diagram) :=
  categorical_homotopy_limit_quasicategory.{u, v, w} J D R

-- A pair of composable edges has a triangle filler compatible with every limit projection.
example (h : (Λ[2, 1] : SSet) ⟶ limit R.diagram) :
    ∃ t : Δ[2] ⟶ limit R.diagram, ∀ j,
      h ≫ limit.π R.diagram j = Λ[2, 1].ι ≫ t ≫ limit.π R.diagram j := by
  have : SSet.Quasicategory (limit R.diagram) := categorical_homotopy_limit_quasicategory J D R
  obtain ⟨t, ht⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide) h
  exact ⟨t, fun j ↦ by rw [ht, Category.assoc]⟩
