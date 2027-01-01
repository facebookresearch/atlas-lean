/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.LineVisits

/-! # The bound for a single coordinate hyperplane -/

namespace MathlibExt.Geometry.MotionIncidences

example (S : Finset Line) (B : Finset (List Bool)) :
    ∑ s ∈ B, (traceOn S {L | Visits [MvPolynomial.X 0] s L}).card ≤ 2 * S.card := by
  apply occupancy (d := 1)
  rw [List.prod_singleton]
  exact MvPolynomial.isHomogeneous_X _ _

end MathlibExt.Geometry.MotionIncidences
