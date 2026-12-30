/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.TrigRoots

/-!
Check both sides at an integer and immediately inside a period,
as well as the order-one case with no interior nodes.
-/

namespace BerryEsseen.VanBeek

example : saw (-1) = 1 / 2 ∧ lower 2 (-1) ≤ saw (-1) ∧ saw (-1) ≤ upper 2 (-1) :=
  ⟨by simp [saw], lower_le_saw (by decide) _, saw_le_upper (by decide) _⟩

example {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    lower 3 x ≤ x - 1 / 2 ∧ x - 1 / 2 ≤ upper 3 x := by
  have hf := Int.fract_eq_self.mpr ⟨hx.le, hx'⟩
  have h : saw x = x - 1 / 2 := by rw [saw_eq (hf.trans_ne hx.ne'), hf]
  rw [← h]
  exact ⟨lower_le_saw (by decide) _, saw_le_upper (by decide) _⟩

example : 1 - 1 / 2 ≤ upper 1 1 :=
  line_le_upper (by decide) ⟨zero_le_one, le_rfl⟩

end BerryEsseen.VanBeek
