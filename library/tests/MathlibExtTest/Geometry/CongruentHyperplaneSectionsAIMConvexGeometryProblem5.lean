/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CongruentHyperplaneSectionsAIMConvexGeometryProblem5

open MathlibExt.Geometry.CongruentHyperplaneSectionsAIMConvexGeometryProblem5Wanted
open scoped Pointwise

-- In particular there are two three-dimensional bodies escaping both alternatives.
example : ∃ K L : Set (En 3),
    ConvexCovering.IsConvexBody K ∧ (0 : En 3) ∈ interior K ∧
    ConvexCovering.IsConvexBody L ∧ (0 : En 3) ∈ interior L ∧
    CongruentCentralHyperplaneSections K L ∧ K ≠ L ∧ K ≠ -L := by
  by_contra h
  apply hyperplaneSectionsDetermineUpToReflection_refuted
  refine ⟨3, le_rfl, fun K L hK hiK hL hiL hs => ?_⟩
  by_cases he : K = L
  · exact Or.inl he
  exact Or.inr (Classical.byContradiction fun hn => h ⟨K, L, hK, hiK, hL, hiL, hs, he, hn⟩)
