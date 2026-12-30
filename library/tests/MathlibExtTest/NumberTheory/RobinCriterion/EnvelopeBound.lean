/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.EnvelopeBound

/-! # Upper bound at the square of a prime under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) :
    primeError 4 ≤ logWeight 4 * (0.05 + 2.1 / 4) := by
  have h := primeError_le rh (x := 4) (by norm_num)
  rw [show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]] at h
  norm_num at h ⊢
  exact h

end MetaMathlibExt.Robin
