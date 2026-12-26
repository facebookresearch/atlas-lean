/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014

open scoped NNReal
open MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014Wanted

example (D : Delone.DeloneSet (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (K₁ K₂ : ℝ≥0)
    (h : Set.BijOn f D integerLattice) (h₁ : 0 < K₁)
    (ha : AntilipschitzWith K₁ ((D : Set _).domRestrict f))
    (hl : LipschitzWith K₂ ((D : Set _).domRestrict f)) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (A B : ℝ≥0),
      0 < A ∧ AntilipschitzWith A L ∧ LipschitzWith B L ∧
        L '' D = {x | ∀ i, ∃ k : ℤ, x i = (k : ℝ)} :=
  deloneBilipschitzRectification_holds D ⟨f, K₁, K₂, h, h₁, ha, hl⟩
