/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.LeastCommonMultiple

/-! # Bounding the difference at a real cutoff of at least one -/

namespace MetaMathlibExt.Robin

example (x : ℝ) (hx : 1 ≤ x) :
    |primePowerSum x - logSigma (Nat.lcmUpto ⌊x⌋₊)| ≤ 8 / Real.sqrt x := by
  obtain ⟨hl, hu, hb⟩ := primePowerSum_sandwich hx
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (sub_le_sub_right hu _).trans hb

end MetaMathlibExt.Robin
