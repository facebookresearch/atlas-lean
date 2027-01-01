/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LindelofHypothesisHardyLittlewoodUpperBoundHolds

/-! # Consequences of the Hardy–Littlewood upper bound -/

namespace MathlibExtTest.NumberTheory.LindelofHypothesisHardyLittlewoodUpperBoundHolds

open MathlibExt.NumberTheory.LindelofHypothesisWanted

example : C62a < ENNReal.ofReal (1 / 5 : ℝ) := by
  have h : C62a ≤ ENNReal.ofReal (1 / 6 : ℝ) := hardyLittlewoodUpperBound_holds
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

example : C62a < ⊤ := by
  have h : C62a ≤ ENNReal.ofReal (1 / 6 : ℝ) := hardyLittlewoodUpperBound_holds
  exact h.trans_lt ENNReal.ofReal_lt_top

end MathlibExtTest.NumberTheory.LindelofHypothesisHardyLittlewoodUpperBoundHolds
