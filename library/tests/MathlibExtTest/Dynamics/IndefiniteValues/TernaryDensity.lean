/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.TernaryDensity
import Mathlib.Tactic.NormNum

/-! # Approximating a negative value in an invertible frame -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g)) :
    ∃ z : Z3, quadForm J (g.mulVec (realCol z)) ∈ Set.Ioo (-2) (-1) := by
  have h := dense_ternary hg hi
  obtain ⟨_, hz, z, rfl⟩ := h.inter_open_nonempty _ isOpen_Ioo
    (Set.nonempty_Ioo.mpr (by norm_num : (-2 : ℝ) < -1))
  exact ⟨z, by simpa only [gram, quadForm_congr] using hz⟩

end MathlibExt.Dynamics.IndefiniteValues
