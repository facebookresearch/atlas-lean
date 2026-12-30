/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988

namespace SphericalCapDiscrepancyErdosProblem988Test

open MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted

/-- The statement is proved and available under its name. -/
example : capDiscrepancyTendsToInfinity := capDiscrepancyTendsToInfinity_holds

/-- For some `n`, every set of `n` points of the sphere has a cap whose number of points differs
from its expected number by more than `100`. -/
example : ∃ n : ℕ, ∀ P : Finset UnitSphere, P.card = n →
    ∃ v t, 100 < |(((P : Set UnitSphere) ∩ sphericalCap v t).ncard : ℝ) -
      normalizedArea (sphericalCap v t) * n| :=
  (capDiscrepancyTendsToInfinity_holds 100).exists

end SphericalCapDiscrepancyErdosProblem988Test
