/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LindelofHypothesisConvexityUpperBoundHolds

open MathlibExt.NumberTheory.LindelofHypothesisWanted

example : C62a ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
  exact convexityUpperBound_holds

example : C62a < ENNReal.ofReal (1 / 3 : ℝ) := by
  exact lt_of_le_of_lt convexityUpperBound_holds (by norm_num)

example : C62a ≠ ⊤ := by
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top convexityUpperBound_holds

example : C62a.toReal ≤ (1 / 4 : ℝ) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top convexityUpperBound_holds
  norm_num at h ⊢
  exact h
