/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PrimeInterval

/-! # A nonempty interval at the threshold -/

namespace MetaMathlibExt.Robin

example : (intervalPrimes 1000).Nonempty := by
  by_contra h
  have hl := intervalPrimes_lower le_rfl
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, zero_mul] at hl
  norm_num at hl

end MetaMathlibExt.Robin
