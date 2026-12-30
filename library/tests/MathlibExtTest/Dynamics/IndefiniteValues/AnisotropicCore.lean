/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.AnisotropicCore

/-! # A one-sided consequence of a gap -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    (ho : Omits 1 (gram g)) : ∃ z, quadForm (gram g) (realCol z) ∈ Set.Ioo (-1) 0 := by
  obtain ⟨z, hz, hm⟩ := small_nonzero hg hi one_ne_zero ho zero_lt_one
  refine ⟨z, (abs_lt.mp hm).1, lt_of_le_of_ne (le_of_not_gt fun hh => ?_) hz⟩
  exact ho z (by rw [one_mul]; exact ⟨hh, (abs_lt.mp hm).2⟩)

end MathlibExt.Dynamics.IndefiniteValues
