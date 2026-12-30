/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.BoundedLifts
import Mathlib.Tactic.NormNum

/-! # A cutoff of one eighth -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {g : M3} (ho : Omits 1 (gram g)) (hd : |g.det| = 1)
    (hne : gram g 0 0 ≠ 0) (hs : |gram g 0 0| ≤ 1 / 64) :
    ∃ f γ : M3, Change γ ∧ gram f = pull (gram g) γ ∧
      f.col 0 = ![1, 0, gram g 0 0 / 2] ∧ ∀ i j, |f i j| ≤ 17 := by
  have h := bounded_lift (δ := 1 / 8) one_ne_zero ho (by norm_num) (by norm_num)
    (by norm_num) (by rw [hd]; norm_num) hne (by norm_num; exact hs)
  norm_num [hd] at h
  exact h

end MathlibExt.Dynamics.IndefiniteValues
