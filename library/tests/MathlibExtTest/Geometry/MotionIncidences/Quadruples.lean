/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Quadruples

/-! # Degenerate segments in a singleton -/

namespace MathlibExt.Geometry.MotionIncidences

example {X : Type} [MetricSpace X] (x : X) :
    (quadruples {x}).card = 1 := by
  simp [quadruples, pairs, Finset.filter_singleton]

example {X : Type} [MetricSpace X] (x : X) :
    ∑ u ∈ distanceSet {x}, distanceMultiplicity {x} u ^ 2 = 0 := by
  simp [distanceSet]

end MathlibExt.Geometry.MotionIncidences
