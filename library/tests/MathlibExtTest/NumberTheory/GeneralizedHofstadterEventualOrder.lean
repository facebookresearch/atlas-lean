/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.NumberTheory.GeneralizedHofstadterEventualOrder

/-!
# Order reversal for the first pair of Hofstadter functions

For `k = 1` the threshold `j / (j + 1)` equals the first root at `j = 1`.
The eventual comparison reverses at `j = 2`.
-/

open Filter MetaMathlibExt

example : ∀ᶠ n in atTop, (hofstadterF 2)^[3] n < (hofstadterF 1)^[2] n ∧
    (hofstadterF 1)^[3] n < (hofstadterF 2)^[4] n := by
  have h := hofstadterF_iterate_eventual_order_succ (k := 1) le_rfl
    (α := 1 / 2) (α' := -Real.goldenConj) (by norm_num)
    ⟨neg_pos.mpr Real.goldenConj_neg, by
      rw [show 1 + 1 = 2 by rfl, neg_sq, Real.goldenConj_sq]
      ring⟩
  exact (h.2.2.2.1 1 (.inl (by norm_num))).and (h.2.2.2.2 2 (.inr (by decide)))
