/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.NullEscape

/-! # Separation and expansion -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : ∃ η : ℝ, 0 < η ∧ Separated η (shear 101) :=
  frame_separated (by rw [shear_det]; exact one_ne_zero)

example {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g)) :
    ∃ f : M3, gram f = gram g ∧ ∀ z : Z3, z ≠ 0 → quadForm (gram f) (realCol z) = 0 →
      2 ≤ ‖f.mulVec (realCol z)‖ := null_escape hg hi zero_lt_two

end MathlibExt.Dynamics.IndefiniteValues
