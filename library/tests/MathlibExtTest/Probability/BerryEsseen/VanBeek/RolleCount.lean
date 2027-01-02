/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.RolleCount

/-!
The count allows no interior nodes. A linear function exercises this
case, including the zero at the right endpoint.
-/

namespace BerryEsseen.VanBeek

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ 1 - x := by
  refine nonneg_of_critical_count (f := fun y => 1 - y) (s := ∅) (t := ∅)
    (continuous_const.sub continuous_id) (by simp) (by simp) (by simp) ?_ (by simp) (by simp) x hx
  intro y _ h
  rw [((hasDerivAt_id' y).const_sub (1 : ℝ)).deriv] at h
  simp at h

end BerryEsseen.VanBeek
