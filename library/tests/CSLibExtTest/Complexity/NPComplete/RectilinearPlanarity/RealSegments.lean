/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RealSegments

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (x y z : ℝ) : SimpleGraph.Segment (x,z) (y,z) = Set.uIcc (x,z) (y,z) :=
  axis_segment (.inr rfl)

example (x : ℝ × ℝ) : SimpleGraph.Segment x x = {x} := by
  rw [axis_segment (.inl rfl), Set.uIcc_self]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
