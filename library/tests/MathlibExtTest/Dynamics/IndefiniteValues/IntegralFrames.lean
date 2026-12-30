/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.IntegralFrames

/-! # First columns and lifted changes -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : ∃ (d : ℤ) (g : M3), d ≠ 0 ∧ Change g ∧
    realCol ![6, 10, -14] = (d : ℝ) • g.col 0 :=
  extend_column (by decide)

example : Change ((liftPlane 2 1 1 1 5 (-3))⁻¹ * liftPlane 0 1 (-1) 0 7 0) :=
  (change_liftPlane (by decide) _ _).inv.mul (change_liftPlane (by decide) _ _)

end MathlibExt.Dynamics.IndefiniteValues
