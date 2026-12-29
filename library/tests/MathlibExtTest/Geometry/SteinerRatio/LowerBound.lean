/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.LowerBound

namespace MathlibExt.Geometry.SteinerRatio

example : (824 / 1000 : ℝ) ≤ steinerRatioConstant :=
  MathlibExt.Geometry.SteinerRatioWanted.chungGrahamLowerBound_wanted

example (x y : Plane) (hne : x ≠ y) :
    (824 / 1000 : ℝ) ≤ steinerLength {x, y} / mstLength {x, y} :=
  ratio_lower (by simp [hne])

example (p : Plane) : Paid {p} 0 :=
  paid_of_spans (es := []) (by simp [Spans])

end MathlibExt.Geometry.SteinerRatio
