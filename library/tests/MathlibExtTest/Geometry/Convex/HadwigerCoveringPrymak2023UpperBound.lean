/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.HadwigerCoveringPrymak2023UpperBound

/-!
# Consequences of the fourteen-translate bound in three dimensions
-/

namespace MathlibExtTest.Geometry.Convex.HadwigerCoveringPrymak2023UpperBound

open ConvexCovering

example : hadwigerCoveringNumber 3 ≤ 14 := by
  apply sInf_le
  exact ⟨14, prymak2023UpperBound, by norm_num⟩

example (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsConvexBody K) :
    IlluminatedByDirections K 14 :=
  (directionalInteriorFormulationsEquivalent 3 (by decide) K hK 14).mpr
    (prymak2023UpperBound K hK)

end MathlibExtTest.Geometry.Convex.HadwigerCoveringPrymak2023UpperBound
