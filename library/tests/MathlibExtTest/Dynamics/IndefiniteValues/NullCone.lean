/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.NullCone
import Mathlib.Tactic.Ring

/-! # A quadratic on an affine null slice -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (t : ℝ) : quadForm J (cone t) = 0 := by
  rw [standard_value]
  simp [cone]
  ring

example (b t : ℝ) : quadForm (pencil b) (cone t) = b := by
  rw [pencil_value]
  simp [cone]
  ring

end MathlibExt.Dynamics.IndefiniteValues
