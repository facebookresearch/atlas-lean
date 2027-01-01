/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RealSumProductExponentNumericalUpperBound

/-! # Test for the numerical upper bound for the real sum-product exponent -/

open Filter MathlibExt.Combinatorics.RealSumProductExponentWanted

example {t : ℝ} (ht : 199999913 / 100000000 < t) :
    ∃ᶠ n : ℕ in atTop, ∃ A : Finset ℝ, A.card = n ∧ sumProductRatio A < t := by
  have h : sumProductExponent ≤ 199999913 / 100000000 :=
    bloomSawinSchildkrautZhelezovNumericalUpperBound_holds
  refine (frequently_lt_of_liminf_lt sumProductLevelMinimum_isBoundedUnder_le.isCoboundedUnder_ge
    (h.trans_lt ht)).mono ?_
  intro n hn
  obtain ⟨A, hA, hmin⟩ := (sumProductLevelMinimum_isLeast n).1
  exact ⟨A, hA, hmin ▸ hn⟩
