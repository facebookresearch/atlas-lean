/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CATZeroSpaceSharedDefs

namespace MathlibExt.Geometry.CATZeroSpaceShared

/-- `IsCATZero` unfolds to its three conjuncts. -/
example (X : Type) [MetricSpace X] :
    IsCATZero X ↔ Nonempty X ∧ IsGeodesicSpace X ∧ IsCAT0FourPoint X := by
  rfl

/-- `IsGeodesicSpace` unfolds to its defining condition. -/
example (X : Type) [MetricSpace X] :
    IsGeodesicSpace X ↔ ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t| := by
  rfl

/-- The empty space is vacuously geodesic. -/
example (X : Type) [MetricSpace X] [IsEmpty X] : IsGeodesicSpace X := by
  simp [IsGeodesicSpace]

/-- The empty space is not CAT(0): the nonemptiness requirement fails. -/
example (X : Type) [MetricSpace X] [IsEmpty X] : ¬ IsCATZero X := by
  simp [IsCATZero]

end MathlibExt.Geometry.CATZeroSpaceShared
