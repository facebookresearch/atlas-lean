/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.MiddleAudit

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : (1 : ℝ) / 7 ≤ (15 : ℝ) / 100 := by
  exact round_inverse (a := 100) (b := 7) (by decide) (by decide)

example : 1 / ((1031 : ℝ) * orderOf (2 : ZMod 1031)) < 271 / 1000000 := by
  have ho : orderOf (2 : ZMod 1031) ∣ 515 := by
    rw [order_dvd_iff (by decide)]
    decide +kernel
  have hp : Allowed 1031 :=
    ⟨by decide +kernel, by decide, (by decide : Odd 515).of_dvd_nat ho, by decide⟩
  simpa using (middle_bounds {1031} (by simp [hp])).1

end MathlibExt.NumberTheory.EvenPseudoprimeSum
