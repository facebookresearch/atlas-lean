/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Cones

namespace MathlibExt.Geometry.SteinerRatio

private def cherry : Plan := ⟨[.a, .b, .c], [(.A, .B)], [.A, .C], []⟩

example (f : Frame) {x : Arm → ℝ}
    (hx : InCone [arms 2 8 0 0 0 0, arms 0 0 2 0 0 0] x) :
    Affordable f [cherry] x :=
  affordable_of_leaf f (w := [(0, 1)]) (by decide +kernel) hx

example : checkLeaf [cherry] [arms 2 8 0 0 0 0] [(0, 0)] = false := by decide +kernel

example : checkLeaf [cherry] [arms 2 2 0 0 0 0] [(0, 1)] = false := by decide +kernel

example (f : Frame) : Affordable f threePlans (arms 3 1 5 0 2 0) :=
  three_affordable f (by norm_num [BoundedCherry]) le_rfl (by norm_num)

example (f : Frame) : Affordable f fourPlans (arms 1 3 5 5 1 3) :=
  four_affordable f (by norm_num [BoundedCherry]) (by norm_num [BoundedCherry])

end MathlibExt.Geometry.SteinerRatio
