/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Fork

namespace MathlibExt.Geometry.SteinerRatio

example {u v w : Plane} (h : Fork u v w) :
    206 * ‖(1 : ℝ) • u - (3 : ℝ) • v‖ + 250 * ‖(1 : ℝ) • u - (0 : ℝ) • w‖ ≤
      250 * ((1 : ℝ) + 3 + 0) :=
  h.shortcut (by norm_num) (by norm_num) le_rfl (Or.inl (by norm_num))

example {u v w : Plane} (h : Fork u v w) :
    206 * ‖(1 : ℝ) • u - (1 : ℝ) • v‖ + 250 * ‖(1 : ℝ) • u - (5 : ℝ) • w‖ ≤
      250 * ((1 : ℝ) + 1 + 5) :=
  h.shortcut (by norm_num) le_rfl (by norm_num) (Or.inr (by norm_num))

example {u v w : Plane} (h : Fork u v w) : h.frame.atInt (dirs true).2 = -v :=
  h.rays.2.2.2

end MathlibExt.Geometry.SteinerRatio
