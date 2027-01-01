/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AxisRectangle.Frame
import Mathlib.Tactic.NormNum

/-! A corner or side obstacle does not puncture the open interior. -/

namespace AxisRectangle.TestsFrame
open AxisRectangle

private abbrev R : Frame ℚ := ((-2,3),(0,4))
example : area R = 20 ∧ ¬Inside R (-2,2) ∧ Inside R (0,2) := by norm_num [R,area,Inside]

end AxisRectangle.TestsFrame
