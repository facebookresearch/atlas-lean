/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.HadwigerCoveringLassak1984SymmetricExactValue
import MathlibExt.Geometry.Convex.CubeCovering

/-! # Consequences of Lassak's sharp bound in dimension three -/

public section

namespace MathlibExtTest.Geometry.Convex.HadwigerCoveringLassak1984SymmetricExactValue

open ConvexCovering

example : CoveredBySmallerPositiveHomothets (coordinateCube 3) 8 := by
  have hK := coordinateCube_isConvexBody 3
  have h : UniformSymmetricInteriorTranslateBound 3 8 := lassak1984SymmetricExactValue.1
  apply (directionalHomothetFormulationsEquivalent 3 (by decide) _ hK 8).mp
  exact (directionalInteriorFormulationsEquivalent 3 (by decide) _ hK 8).mpr
    (h _ hK (coordinateCube_isCentrallySymmetric 3))

example : ¬ UniformSymmetricInteriorTranslateBound 3 7 := by
  intro h
  exact (by decide : ¬ 8 ≤ 7) (lassak1984SymmetricExactValue.2 h)

example : symmetricHadwigerCoveringNumber 3 = (8 : WithTop ℕ) := by
  simpa using symmetricHadwigerCoveringNumber_eq_of_isLeast lassak1984SymmetricExactValue

end MathlibExtTest.Geometry.Convex.HadwigerCoveringLassak1984SymmetricExactValue
