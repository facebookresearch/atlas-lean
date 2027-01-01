/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeBruijnNewmanRodgersTaoNegativeTimeWanted

namespace MathlibExtTest.NumberTheory.DeBruijnNewmanRodgersTaoNegativeTimeWanted

open MathlibExt.NumberTheory.DeBruijnNewman
open MathlibExt.NumberTheory.DeBruijnNewmanWanted

example : ∃ z : ℂ, H (-1) z = 0 ∧ z.im ≠ 0 := by
  by_contra! h
  exact rodgersTaoNegativeTime_wanted (-1) (by norm_num) h

end MathlibExtTest.NumberTheory.DeBruijnNewmanRodgersTaoNegativeTimeWanted
